/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
def M19 : Nat := 524287

set_option maxHeartbeats 8000000 in
def hoPosPack (r : Nat) : Nat :=
  match r with
  | 0 => 471025383715029731633853071497414442206606274151476597296814800069083875080404443950922526116150460686844118318271611426408885711674464003422977988140659746184903285995058841773634262129792262959665142616848119288026908168352661088380676669680590758509221815102132065581135223934708358709573063743324526729624445990743112372120658146184565372351843550851187718182770900403892746756321949443360003335439527865660525236454400
  | 1 => 249028022497735115481479513229350885990059542096948520207724326883329830697567087647126396868522921500883110160449615322386374384333446289041074260352141837144351542552721322721286784797890546545934258399518723690300717773358458631252722622962779613367232439910294184224670503932976470141767394815745787698938971313620339571274080162576690894562971908206907888831070799101914191187110825204473614783083523736118180305698816
  | 2 => 1108280248966161158723969411740559065140264714846502333340174023839701768433711141252864398831693105970142352131353165873175270327962044908443888642811625682154290032290347104388881528334652841962366134533336834292779433873472730821011215604371371190914460465777151486706446213199720077097587790382737780903471171648864192330172719560632318489634771215791803932921289200730073181376557993083595113018781582461026547479348480
  | 3 => 5488552984860924070570743187678677523642326314383310073335594859272979079192856263029535757641789551070532299284470367012153375262130747656116687984947993368269662454187121541914227236903421216792488439789908222845249502827915355879001548664144686719335566067165564217433658169111934699900006262377196652476078621098639696969578568430904354511910695354851798766178552793483278194065245032375048067997682208602383663705
  | 4 => 2487202281540741011062463327725314642550781556370600580725389143167464302986576197984825318437849913180141559863084623667314170210739892942906277157143718420101851610907897815488351029218811963899686734937366684462566778196136144670186449039726168360043130209774466213764599501876716781359792376443940624872994998329680100567503657094045332024947561011926456862965703833568108686846349433188652732852409444539253015969792
  | _ => 0
set_option maxHeartbeats 8000000 in
def hoPos (r c : Nat) : Nat := (hoPosPack r >>> (8 * c)) &&& 255

set_option maxHeartbeats 8000000 in
def hoNegPack (r : Nat) : Nat :=
  match r with
  | 0 => 985305312581159150471713487430999165928801132481733728069759489746493258681364375520028814011891994761559344407882432596905170402600997621866294462882034642830386961248425589406214368331824855542771685662085149336473426872737485385518792567212049088292935827876301658373987386387312770319691354428041533369675752210635958480223465373103531166217432407245077079076388911002264283508140622757517349125739249688
  | 1 => 1080826420372049206111753803898665561762103252958895059586837303947122280605200755791323476760309916493631560840250773302517858990016944552747531298542962529305779396782956933429190170289833633530148438657737615063414250916629217162683847144435700508022157703850962106595890241113701312604101436679589117570181351827138816481565995488109239117491212622068462504080983593708311297063729857144977242980310043844918333869340
  | 2 => 26387596867943170531811815955703609888325068992910308153273533626623639067049099509550261542346101741782185662997052119648471039333163371344266539923144223173322103224553818437795955869160463953854085050645760013169193209974285481995342087453015835559243758288396635890048038053804408818910169061843390342990194526245921417210907164160199119500912194610220912484080655933249876722457415710272367576978608225996701711
  | 3 => 112405462853757509656335968064874293613358541487534733859807248369970260431846251392731993653272123035186920680896047918240532499270225395778260580567928048622478569089308293816876204491308042595098404220997170802771465691746223131041857576281589083708816000649384166582446603009545951025595615802302408951227539265015047063763229932993465542534857503993166892799291378408129891832482753060512944436004681861201048910168064
  | 4 => 1106761188110400301969398179379885399904378088195607177595631909304933750848007274483567558128420923403566326864585235820873479445324139071443518464650829136555922488741646638280464557555936506245371292789587607478219730937274586891072049913093898697811419779802413103586462321893151126815448265135032793279120707064308226450569247661917778345052116616588754122313025936834148814048096643349189703742034007655754378888037693
  | _ => 0
set_option maxHeartbeats 8000000 in
def hoNeg (r c : Nat) : Nat := (hoNegPack r >>> (8 * c)) &&& 255

set_option maxHeartbeats 8000000 in
def haPosPack (r : Nat) : Nat :=
  match r with
  | 0 => 2958708275117981446540066109868565570871874591643511775725048040931228287681630846029242915199851323687827624889740727447522297752624135250974200344059307259004527548026469748028848332569129542160872706105375377878623617075438667797744878832312565167878370450829326752092327020029537922673118279916775908391901878117960241853368824612656927418909193616725166703379535253968173013153686682034617115128509304373367739937
  | 1 => 305656315834739836260234309944686155429280832991644215215276016372002781029687141920901029782591743918137587701682261673281837156159229577202729237075637935453244765884563920026642514078332267181122731124458147375572076932301043876645027109773174850362450592405156199283773998200592745152698600445874865056795249633474439642736395761392769005878777442174103065072736212252949251720366291297353779209363527839560175617835008
  | 2 => 471025383715029731633853071497414442206606274151476597296814800069083875080404443950922526116150460686844118318271611426408885711674464003422977988140659746184903285995058841773634262129792262959665142616848119288026908168352661088380676669680590758509221815102132065581135223934708358709573063743324526729624445990743112372120658146184565372351843550851187718182770900403892746756321949443360003335439527865660525236454400
  | 3 => 761681078893204555902006833764537818160678680252813704096179602273264367928288211427735648036220596041019645628178443678235359697730815377589190897936442815078878241841818871041475550815243537739897532602014997055179516749106381784765338721771245369949887703060595648173847272196789466690728497511966996136930304260389539275793172348106362848689138412379124812025514613158469700290989738937341973255988318004287805325312
  | 4 => 1605042263436577092516992932481867066544489555693286946065603240366751545333911798824920764660830666553502975087780871572900408083264879377246926686873204719977982167641718020457284813497767599410743573868474261553669555627557614149211484122539230987971002355366539358160945465919626256840785395483321199233825801153091766803281508905436358948485217406836474368183123324232086972841379573000473193921347822591590115533914146
  | _ => 0
set_option maxHeartbeats 8000000 in
def haPos (r c : Nat) : Nat := (haPosPack r >>> (8 * c)) &&& 255

set_option maxHeartbeats 8000000 in
def haNegPack (r : Nat) : Nat :=
  match r with
  | 0 => 526684303678042861960254147257694666362645267125050514492014363714287599011376611840604137343629885733373257046324612852323181841669417616471561486739625532347653325262004243576790635549733950700205130740256102538321151404744295735529248521793260456225137666031302880371045707581894671775418672907728766596114738126763999736307286592765568316251450263065338794596653997868950277190031581609179001431930399592419577902923776
  | 1 => 1266587664280041450927791620186393427434074474554236449017998539101159542355016171084704313081095430062372219644354335815435822550857471723739744995817117417283325410562515280897520817687285217698604235745010425123549214621303084857296047349898923247958059527412221618159051109735998395006110893133739331229726407068183521393790863068520391376089208091905447453508891025919785437574821442181352540205582691751345913875
  | 2 => 985305312581159150471713487430999165928801132481733728069759489746493258681364375520028814011891994761559344407882432596905170402600997621866294462882034642830386961248425589406214368331824855542771685662085149336473426872737485385518792567212049088292935827876301658373987386387312770319691354428041533369675752210635958480223465373103531166217432407245077079076388911002264283508140622757517349125739249688
  | 3 => 553380594055162404465778535989468560936912638504925046094305397858086830871733674468729187511998414949584941984828935325541268666868472406775799999541451020003801865182411734477799241145694716995968435511107863414915289654450878567831596724695747011846243648331218335496941870331868023858511919136191465204989033854527843394303271756125450220511841651518323088025732956616080663451016343725199298752237749983815111147142475
  | 4 => 87422114171182293055929903059958900160529191228455628554131615714347813403969411167155895615637663861564740883336881161476433087670795574938439068041288029121310519565735673011803773864998048416453523002705037987630343377860441772279325446623193233394466152463449878337597884132109149009850699888013633066568084513579491541705516829827803397219643445718711192760388536845353663125874927645324581982142086468654992384
  | _ => 0
set_option maxHeartbeats 8000000 in
def haNeg (r c : Nat) : Nat := (haNegPack r >>> (8 * c)) &&& 255

set_option maxHeartbeats 8000000 in
def colVal (isAlt : Bool) (r c : Nat) : Nat :=
  let pos := if isAlt then haPos r c else hoPos r c
  let neg := if isAlt then haNeg r c else hoNeg r c
  if neg == 0 then pos else M19 - neg

set_option maxHeartbeats 8000000 in
def rep2 : Nat → Nat → Nat → Nat
  | 0, val, _ => val
  | d + 1, val, sh =>
    let h := rep2 d val sh
    h ||| (h <<< (sh * 2 ^ d))

-- Build n copies of val at stride sh (for n <= 11)
set_option maxHeartbeats 8000000 in
def repN (val sh : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => val ||| (repN val sh n <<< sh)

set_option maxHeartbeats 8000000 in
def mask19_8  : Nat := rep2 8 M19 40
set_option maxHeartbeats 8000000 in
def mask3_8   : Nat := rep2 8 3 40
set_option maxHeartbeats 8000000 in
def bias2D    : Nat := rep2 8 (M19 * M19) 40
set_option maxHeartbeats 8000000 in
def mask19_12 : Nat := rep2 12 M19 40
set_option maxHeartbeats 8000000 in
def mask3_12  : Nat := rep2 12 3 40
set_option maxHeartbeats 8000000 in
def bit19_12  : Nat := rep2 12 (1 <<< 19) 40
set_option maxHeartbeats 8000000 in
def mask19_q  : Nat := rep2 4 M19 40
set_option maxHeartbeats 8000000 in
def mask19_p  : Nat := rep2 4 M19 640
set_option maxHeartbeats 8000000 in
def mask19_k  : Nat := rep2 4 M19 10240

set_option maxHeartbeats 8000000 in
def foldSmall (mask x : Nat) : Nat :=
  let x1 := (x &&& mask) + ((x >>> 19) &&& mask)
  (x1 &&& mask) + ((x1 >>> 19) &&& mask)

set_option maxHeartbeats 8000000 in
def packBlock16 (f : Nat → Nat) (b stride : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | d + 1, acc => go d ((acc <<< stride) ||| f (16 * b + d))
  go 16 0

structure Vec5 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat

set_option maxHeartbeats 8000000 in
def Vec5.get (v : Vec5) : Nat → Nat
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | 3 => v.x3
  | _ => v.x4

set_option maxHeartbeats 8000000 in
def Vec5.ofFn (f : Nat → Nat) : Vec5 :=
  { x0 := f 0, x1 := f 1, x2 := f 2, x3 := f 3, x4 := f 4 }

structure Vec11 (α : Type) where
  b0 : α
  b1 : α
  b2 : α
  b3 : α
  b4 : α
  b5 : α
  b6 : α
  b7 : α
  b8 : α
  b9 : α
  b10 : α

set_option maxHeartbeats 8000000 in
def Vec11.get {α : Type} (v : Vec11 α) : Nat → α
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | 6 => v.b6
  | 7 => v.b7
  | 8 => v.b8
  | 9 => v.b9
  | _ => v.b10

set_option maxHeartbeats 8000000 in
def Vec11.ofFn {α : Type} (f : Nat → α) : Vec11 α :=
  { b0 := f 0, b1 := f 1, b2 := f 2, b3 := f 3, b4 := f 4,
    b5 := f 5, b6 := f 6, b7 := f 7, b8 := f 8, b9 := f 9, b10 := f 10 }

structure RowBlocks where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat

set_option maxHeartbeats 8000000 in
def mkRowBlocks (isAlt : Bool) (b stride : Nat) : RowBlocks :=
  let fp := if isAlt then haPos else hoPos
  let fn := if isAlt then haNeg else hoNeg
  { p0 := packBlock16 (fp 0) b stride, p1 := packBlock16 (fp 1) b stride,
    p2 := packBlock16 (fp 2) b stride, p3 := packBlock16 (fp 3) b stride,
    p4 := packBlock16 (fp 4) b stride,
    n0 := packBlock16 (fn 0) b stride, n1 := packBlock16 (fn 1) b stride,
    n2 := packBlock16 (fn 2) b stride, n3 := packBlock16 (fn 3) b stride,
    n4 := packBlock16 (fn 4) b stride }

set_option maxHeartbeats 8000000 in
def linCombBlock (u : Vec5) (rb : RowBlocks) (mask : Nat) : Nat :=
  let s := u.x0 * rb.p0 + (M19 - u.x0) * rb.n0 +
           u.x1 * rb.p1 + (M19 - u.x1) * rb.n1 +
           u.x2 * rb.p2 + (M19 - u.x2) * rb.n2 +
           u.x3 * rb.p3 + (M19 - u.x3) * rb.n3 +
           u.x4 * rb.p4 + (M19 - u.x4) * rb.n4
  foldSmall mask s

structure MatTables where
  isAlt : Bool
  qb : Vec11 RowBlocks
  pb : Vec11 RowBlocks
  kb : Vec11 RowBlocks

set_option maxHeartbeats 8000000 in
def mkMatTables (isAlt : Bool) : MatTables :=
  { isAlt := isAlt
    qb := Vec11.ofFn (fun b => mkRowBlocks isAlt b 40)
    pb := Vec11.ofFn (fun b => mkRowBlocks isAlt b 640)
    kb := Vec11.ofFn (fun b => mkRowBlocks isAlt b 10240) }

set_option maxHeartbeats 8000000 in
def powMod19Go : Nat → Nat → Nat → Nat → Nat
  | 0, _, r, _ => r
  | f + 1, b, r, exp =>
    if exp == 0 then r
    else
      let r' := if exp % 2 == 1 then (r * b) % M19 else r
      powMod19Go f ((b * b) % M19) r' (exp / 2)

set_option maxHeartbeats 8000000 in
def powMod19 (a e : Nat) : Nat := powMod19Go 20 (a % M19) 1 e

set_option maxHeartbeats 8000000 in
def inv19 (a : Nat) : Nat := powMod19 a (M19 - 2)

set_option maxHeartbeats 8000000 in
def sub19 (a b : Nat) : Nat :=
  if a >= b then a - b else a + M19 - b

set_option maxHeartbeats 8000000 in
def dot5 (u v : Vec5) : Nat :=
  (u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4) % M19

set_option maxHeartbeats 8000000 in
def findNz5 (v : Vec5) : Option Nat :=
  if v.x0 % M19 != 0 then some 0
  else if v.x1 % M19 != 0 then some 1
  else if v.x2 % M19 != 0 then some 2
  else if v.x3 % M19 != 0 then some 3
  else if v.x4 % M19 != 0 then some 4
  else none

set_option maxHeartbeats 8000000 in
def pickFrees5 (p0 p1 : Nat) : Nat → List Nat
  | 0 => []
  | c + 1 =>
    let rest := pickFrees5 p0 p1 c
    if c != p0 && c != p1 then c :: rest else rest

set_option maxHeartbeats 8000000 in
def nullspace2x5 (vi vj : Vec5) : Option (Vec5 × Vec5 × Vec5) :=
  match findNz5 vi with
  | none => none
  | some p0 =>
    let inv0 := inv19 (vi.get p0)
    let r0 := Vec5.ofFn (fun c => (vi.get c * inv0) % M19)
    let f1 := vj.get p0 % M19
    let r1 := Vec5.ofFn (fun c => sub19 (vj.get c % M19) ((f1 * r0.get c) % M19))
    match findNz5 r1 with
    | none => none
    | some p1 =>
      let inv1 := inv19 (r1.get p1)
      let r1' := Vec5.ofFn (fun c => (r1.get c * inv1) % M19)
      let f0 := r0.get p1 % M19
      let r0' := Vec5.ofFn (fun c => sub19 (r0.get c) ((f0 * r1'.get c) % M19))
      let mkVec (fc : Nat) : Vec5 :=
        Vec5.ofFn (fun c =>
          if c == fc then 1
          else if c == p0 then sub19 0 (r0'.get fc)
          else if c == p1 then sub19 0 (r1'.get fc)
          else 0)
      match pickFrees5 p0 p1 5 with
      | [c0, c1, c2] => some (mkVec c0, mkVec c1, mkVec c2)
      | _ => none

-- Precompute masks for n = 1..11 concatenated 4096-lane blocks (indexed by n - 1 ∈ 0..10)!
-- Stride per 4096-lane block = 40 * 4096 = 163840 bits!
set_option maxHeartbeats 8000000 in
def blkBits : Nat := 163840

set_option maxHeartbeats 8000000 in
def bit19_4 : Nat := rep2 4 (1 <<< 19) 40
set_option maxHeartbeats 8000000 in
def shapeEQ_LT : Nat :=
  let rec goK : Nat → Nat → Nat
    | 0, acc => acc
    | dk + 1, acc =>
      let rec goL : Nat → Nat → Nat
        | 0, accL => accL
        | dl + 1, accL =>
          let accL' := if dk < dl then accL ||| (bit19_4 <<< (40 * (256 * dk + 16 * dl))) else accL
          goL dl accL'
      goK dk (goL 16 acc)
  goK 16 0

set_option maxHeartbeats 8000000 in
def tri2D : Nat :=
  let rec goL : Nat → Nat → Nat
    | 0, acc => acc
    | dl + 1, acc =>
      let rec goM : Nat → Nat → Nat
        | 0, accM => accM
        | dm + 1, accM =>
          let accM' := if dl < dm then accM ||| (1 <<< (40 * (16 * dl + dm) + 19)) else accM
          goM dm accM'
      goL dl (goM 16 acc)
  goL 16 0

set_option maxHeartbeats 8000000 in
def shapeLT_EQ : Nat := rep2 4 tri2D (40 * 256)
set_option maxHeartbeats 8000000 in
def shapeEQ_EQ : Nat := shapeEQ_LT &&& shapeLT_EQ

structure MultiMasks where
  m19 : Nat
  m3  : Nat
  b19 : Nat
  reqLT : Nat
  reqEQ : Nat

set_option maxHeartbeats 8000000 in
def mkMultiMasks (cnt : Nat) : MultiMasks :=
  let n := cnt + 1
  let m19 := repN mask19_12 blkBits n
  let m3  := repN mask3_12 blkBits n
  let b19 := repN bit19_12 blkBits n
  let prefLT := repN bit19_12 blkBits cnt
  let prefEQ := repN shapeLT_EQ blkBits cnt
  { m19 := m19, m3 := m3, b19 := b19,
    reqLT := prefLT ||| (shapeEQ_LT <<< (blkBits * cnt)),
    reqEQ := prefEQ ||| (shapeEQ_EQ <<< (blkBits * cnt)) }

structure ShapeCache where
  m19_8 : Nat
  m3_8 : Nat
  b2D : Nat
  m19_q : Nat
  m19_p : Nat
  m19_k : Nat
  mm : Vec11 MultiMasks

set_option maxHeartbeats 8000000 in
def mkShapeCache : ShapeCache :=
  { m19_8 := mask19_8, m3_8 := mask3_8, b2D := bias2D,
    m19_q := mask19_q, m19_p := mask19_p, m19_k := mask19_k,
    mm := Vec11.ofFn mkMultiMasks }

set_option maxHeartbeats 8000000 in
def fold2DC (sc : ShapeCache) (x : Nat) : Nat :=
  let x1 := (x &&& sc.m19_8) + ((x >>> 19) &&& sc.m19_8) + ((x >>> 38) &&& sc.m3_8)
  let x2 := (x1 &&& sc.m19_8) + ((x1 >>> 19) &&& sc.m3_8)
  (x2 &&& sc.m19_8) + ((x2 >>> 19) &&& sc.m3_8)

set_option maxHeartbeats 8000000 in
def checkMulti3D (mm : MultiMasks) (d reqBits : Nat) : Bool :=
  let x1 := (d &&& mm.m19) + ((d >>> 19) &&& mm.m19) + ((d >>> 38) &&& mm.m3)
  let x2 := (x1 &&& mm.m19) + ((x1 >>> 19) &&& mm.m3)
  let nz0 := (x2 + mm.m19) &&& mm.b19
  let nzM := ((x2 ^^^ mm.m19) + mm.m19) &&& mm.b19
  let ok := nz0 &&& nzM
  (ok &&& reqBits) == reqBits

set_option maxHeartbeats 8000000 in
def clearExcMultiGo (b19 bj bl bm acc : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => acc
  | (k, l, m) :: rest =>
    let acc' :=
      if l / 16 == bl && m / 16 == bm then
        let bk := k / 16
        let lane := 4096 * (bk - bj) + 256 * (k % 16) + 16 * (l % 16) + (m % 16)
        acc &&& (b19 ^^^ (1 <<< (40 * lane + 19)))
      else acc
    clearExcMultiGo b19 bj bl bm acc' rest

set_option maxHeartbeats 8000000 in
def clearExcMulti (b19 req : Nat) (exc : List (Nat × Nat × Nat)) (bj bl bm : Nat) : Nat :=
  clearExcMultiGo b19 bj bl bm req exc

-- Build cumulative-packed K vector for blocks bj..10
set_option maxHeartbeats 8000000 in
def buildKPrefix (arr : Vec11 RowBlocks) (u : Vec5) (m19_k bj : Nat) : Vec11 Nat :=
  let k0 := if 0 < bj then 0 else linCombBlock u arr.b0 m19_k
  let k1 := if 1 < bj then 0 else linCombBlock u arr.b1 m19_k
  let k2 := if 2 < bj then 0 else linCombBlock u arr.b2 m19_k
  let k3 := if 3 < bj then 0 else linCombBlock u arr.b3 m19_k
  let k4 := if 4 < bj then 0 else linCombBlock u arr.b4 m19_k
  let k5 := if 5 < bj then 0 else linCombBlock u arr.b5 m19_k
  let k6 := if 6 < bj then 0 else linCombBlock u arr.b6 m19_k
  let k7 := if 7 < bj then 0 else linCombBlock u arr.b7 m19_k
  let k8 := if 8 < bj then 0 else linCombBlock u arr.b8 m19_k
  let k9 := if 9 < bj then 0 else linCombBlock u arr.b9 m19_k
  let k10 := linCombBlock u arr.b10 m19_k
  let p0 := k0
  let p1 := if 1 < bj then 0 else if 1 == bj then k1 else p0 ||| (k1 <<< (blkBits * (1 - bj)))
  let p2 := if 2 < bj then 0 else if 2 == bj then k2 else p1 ||| (k2 <<< (blkBits * (2 - bj)))
  let p3 := if 3 < bj then 0 else if 3 == bj then k3 else p2 ||| (k3 <<< (blkBits * (3 - bj)))
  let p4 := if 4 < bj then 0 else if 4 == bj then k4 else p3 ||| (k4 <<< (blkBits * (4 - bj)))
  let p5 := if 5 < bj then 0 else if 5 == bj then k5 else p4 ||| (k5 <<< (blkBits * (5 - bj)))
  let p6 := if 6 < bj then 0 else if 6 == bj then k6 else p5 ||| (k6 <<< (blkBits * (6 - bj)))
  let p7 := if 7 < bj then 0 else if 7 == bj then k7 else p6 ||| (k7 <<< (blkBits * (7 - bj)))
  let p8 := if 8 < bj then 0 else if 8 == bj then k8 else p7 ||| (k8 <<< (blkBits * (8 - bj)))
  let p9 := if 9 < bj then 0 else if 9 == bj then k9 else p8 ||| (k9 <<< (blkBits * (9 - bj)))
  let p10 := if 10 == bj then k10 else p9 ||| (k10 <<< (blkBits * (10 - bj)))
  { b0 := p0, b1 := p1, b2 := p2, b3 := p3, b4 := p4,
    b5 := p5, b6 := p6, b7 := p7, b8 := p8, b9 := p9, b10 := p10 }

set_option maxHeartbeats 8000000 in
def checkPairLoopBM (sc : ShapeCache) (exc : List (Nat × Nat × Nat)) (bj shJ : Nat)
    (hasExc : Bool) (qX qY qZ : Vec11 Nat)
    (bl : Nat) (mm : MultiMasks) (pXl pYl pZl kx ky kz : Nat) (bm : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let qXm := qX.get bm; let qYm := qY.get bm; let qZm := qZ.get bm
    let mYZ := fold2DC sc (pYl * qZm + sc.b2D - pZl * qYm)
    let mZX := fold2DC sc (pZl * qXm + sc.b2D - pXl * qZm)
    let mXY := fold2DC sc (pXl * qYm + sc.b2D - pYl * qXm)
    let reqBase := if bl == bm then mm.reqEQ else mm.reqLT
    let req0 := (reqBase >>> shJ) <<< shJ
    let req := if hasExc then clearExcMulti mm.b19 req0 exc bj bl bm else req0
    if req == 0 then checkPairLoopBM sc exc bj shJ hasExc qX qY qZ bl mm pXl pYl pZl kx ky kz (bm + 1) rem
    else
      let d := kx * mYZ + ky * mZX + kz * mXY
      if checkMulti3D mm d req then checkPairLoopBM sc exc bj shJ hasExc qX qY qZ bl mm pXl pYl pZl kx ky kz (bm + 1) rem else false

set_option maxHeartbeats 8000000 in
def checkPairLoopBL (sc : ShapeCache) (exc : List (Nat × Nat × Nat)) (bj shJ : Nat)
    (hasExc : Bool) (pX pY pZ qX qY qZ kPX kPY kPZ : Vec11 Nat) (bl : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let cnt := bl - bj
    let mm := sc.mm.get cnt
    let pXl := pX.get bl; let pYl := pY.get bl; let pZl := pZ.get bl
    let kx := kPX.get bl; let ky := kPY.get bl; let kz := kPZ.get bl
    if checkPairLoopBM sc exc bj shJ hasExc qX qY qZ bl mm pXl pYl pZl kx ky kz bl (11 - bl)
    then checkPairLoopBL sc exc bj shJ hasExc pX pY pZ qX qY qZ kPX kPY kPZ (bl + 1) rem else false

set_option maxHeartbeats 8000000 in
def checkPair (sc : ShapeCache) (tbl : MatTables) (i j : Nat) (exc : List (Nat × Nat × Nat)) : Bool :=
  let vi := Vec5.ofFn (fun r => colVal tbl.isAlt r i)
  let vj := Vec5.ofFn (fun r => colVal tbl.isAlt r j)
  match nullspace2x5 vi vj with
  | none => false
  | some (u0, u1, u2) =>
    if dot5 u0 vi != 0 || dot5 u1 vi != 0 || dot5 u2 vi != 0 ||
       dot5 u0 vj != 0 || dot5 u1 vj != 0 || dot5 u2 vj != 0 then false
    else
      let bj := j / 16
      let dj := j % 16
      let shJ := 40 * 256 * (dj + 1)
      let mk11 (arr : Vec11 RowBlocks) (u : Vec5) (mask : Nat) : Vec11 Nat :=
        Vec11.ofFn (fun b => if b < bj then 0 else linCombBlock u (arr.get b) mask)
      let pX := mk11 tbl.pb u0 sc.m19_p
      let pY := mk11 tbl.pb u1 sc.m19_p
      let pZ := mk11 tbl.pb u2 sc.m19_p
      let qX := mk11 tbl.qb u0 sc.m19_q
      let qY := mk11 tbl.qb u1 sc.m19_q
      let qZ := mk11 tbl.qb u2 sc.m19_q
      let kPX := buildKPrefix tbl.kb u0 sc.m19_k bj
      let kPY := buildKPrefix tbl.kb u1 sc.m19_k bj
      let kPZ := buildKPrefix tbl.kb u2 sc.m19_k bj
      let hasExc := match exc with | [] => false | _ => true
      checkPairLoopBL sc exc bj shJ hasExc pX pY pZ qX qY qZ kPX kPY kPZ bj (11 - bj)

set_option maxHeartbeats 8000000 in
def checkPairListGo (sc : ShapeCache) (tbl : MatTables) : List (Nat × Nat × List (Nat × Nat × Nat)) → Bool
  | [] => true
  | (i, j, exc) :: rest =>
    if checkPair sc tbl i j exc then checkPairListGo sc tbl rest else false

set_option maxHeartbeats 8000000 in
def checkPairList (isAlt : Bool) (pairs : List (Nat × Nat × List (Nat × Nat × Nat))) : Bool :=
  checkPairListGo mkShapeCache (mkMatTables isAlt) pairs

set_option maxHeartbeats 8000000 in
theorem checkPairListGo_append (sc : ShapeCache) (tbl : MatTables)
    (a b : List (Nat × Nat × List (Nat × Nat × Nat)))
    (ha : checkPairListGo sc tbl a = true) (hb : checkPairListGo sc tbl b = true) :
    checkPairListGo sc tbl (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    match hd with
    | (i, j, exc) =>
      simp only [List.cons_append, checkPairListGo] at ha ⊢
      cases h : checkPair sc tbl i j exc
      · rw [h] at ha; cases ha
      · rw [h] at ha; exact ih ha

set_option maxHeartbeats 8000000 in
theorem checkPairList_append (isAlt : Bool)
    (a b : List (Nat × Nat × List (Nat × Nat × Nat)))
    (ha : checkPairList isAlt a = true) (hb : checkPairList isAlt b = true) :
    checkPairList isAlt (a ++ b) = true :=
  checkPairListGo_append mkShapeCache (mkMatTables isAlt) a b ha hb

end Conjectures.TriangleLogSaving.Ok03.Base
