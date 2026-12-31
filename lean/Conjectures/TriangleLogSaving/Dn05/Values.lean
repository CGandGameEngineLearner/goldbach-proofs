import Conjectures.TriangleLogSaving.Dn05.Core
namespace DN1439
open DC1429
def left0 : List Col := [
  (21005065769,4363,0,0),
  (23615314319,8161,0,0),
  (23929309409,12277,0,0),
  (22260273197,13001,0,0),
  (23054215087,0,14387,0),
  (22465753307,18433,0,0),
  (23303816099,0,0,33529),
  (23790188969,0,36779,0),
  (21695084119,46997,0,0),
  (25737654689,83563,0,0),
  (24518568397,0,122011,0),
  (21750955979,135607,0,0),
  (26340508499,116537,0,0),
  (25016779057,118931,0,0),
  (23021644157,0,0,122041),
  (24381576367,0,117251,0),
  (24181425689,70123,0,0),
  (22855705507,40961,0,0),
  (23375920639,0,32561,0),
  (22917531067,19447,0,0),
  (27133502177,21031,0,0),
  (20988913457,11369,0,0),
  (24591021989,8269,0,0),
  (23534113789,6691,0,0),
  (23225733757,0,6199,0),
  (22124137709,0,4363,0),
  (20747780239,0,0,0)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkleft0 : (left0.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndleft0 : increases (sorted left0) = true := by decide +kernel
def right0 : List Col := [
  (27192160949,0,0,4363),
  (25342878839,0,0,8161),
  (21578559479,0,0,12277),
  (25340470117,13001,0,0),
  (24633378239,14387,0,0),
  (24525243047,0,0,18433),
  (26917303487,0,0,33529),
  (26914588849,0,0,36779),
  (25363456049,0,0,46997),
  (24627799397,0,0,83563),
  (23632616429,0,0,122011),
  (27452771669,0,0,160397),
  (23677274587,0,135607,0),
  (24513208339,116537,0,0),
  (22079559847,0,0,118931),
  (25662513377,0,122041,0),
  (26486048989,0,0,117251),
  (25180584797,0,0,70123),
  (24231832237,0,0,40961),
  (24424731017,0,0,32561),
  (25089877649,19447,0,0),
  (24879306139,0,0,21031),
  (26836484287,0,11369,0),
  (22110811249,0,8269,0),
  (25622581129,0,6691,0),
  (27395214599,0,0,6199),
  (27259394779,0,0,4363)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkright0 : (right0.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndright0 : increases (sorted right0) = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem flen0 : (left0.flatMap items).length = (right0.flatMap items).length := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fvis0 : ranking (seen left0) = ranking (seen right0) := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fprime0 : primeCount right0 < primeCount left0 := by decide +kernel
def left1 : List Col := [
  (24879537029,0,4423,0),
  (25518020617,5479,0,0),
  (23732044009,0,0,7901),
  (24797109979,0,8627,0),
  (25810461049,6563,0,0),
  (22553315027,10321,0,0),
  (21989297857,18143,0,0),
  (21274821559,21341,0,0),
  (22112866969,33941,0,0),
  (22086537197,48371,0,0),
  (24612218909,0,0,63317),
  (24590761717,67607,0,0),
  (27028846069,79201,0,0),
  (23467311859,89009,0,0),
  (24183659917,90439,0,0),
  (20997307259,95203,0,0),
  (22128445169,121019,0,0),
  (24522737857,72031,0,0),
  (23258720717,0,54629,0),
  (20789872567,0,41057,0),
  (27384169489,0,35839,0),
  (21205038157,21023,0,0),
  (26483923667,21013,0,0),
  (23295281707,13681,0,0),
  (22494795569,7789,0,0),
  (24699508859,0,0,9643),
  (23235894767,0,8887,0),
  (21762596627,0,7043,0),
  (26728977487,6551,0,0),
  (23715944387,4447,0,0),
  (20747802769,0,0,0)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkleft1 : (left1.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndleft1 : increases (sorted left1) = true := by decide +kernel
def right1 : List Col := [
  (26998745089,0,0,4423),
  (25510960259,0,0,5479),
  (22851161519,0,0,7901),
  (27194274847,0,0,8627),
  (24169579789,6563,0,0),
  (26642496479,0,0,10321),
  (25698710137,0,0,18143),
  (25865270659,21341,0,0),
  (26862180157,0,33941,0),
  (24540573037,0,48371,0),
  (21937416617,0,63317,0),
  (27224781719,0,0,67607),
  (21834290129,0,79201,0),
  (23402443619,0,89009,0),
  (23844332789,90439,0,0),
  (25457567809,95203,0,0),
  (26381198999,0,0,182851),
  (27253417889,0,0,121019),
  (25915610137,0,0,72031),
  (22993920889,0,0,54629),
  (25412935529,0,0,41057),
  (22202192297,0,0,35839),
  (26496527257,21023,0,0),
  (21832685107,0,0,21013),
  (25563877697,0,0,13681),
  (24242725847,0,7789,0),
  (25805755739,0,9643,0),
  (22312737757,0,0,8887),
  (21762836089,0,7043,0),
  (20989482967,0,0,6551),
  (27497964079,0,0,4447)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkright1 : (right1.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndright1 : increases (sorted right1) = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem flen1 : (left1.flatMap items).length = (right1.flatMap items).length := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fvis1 : ranking (seen left1) = ranking (seen right1) := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fprime1 : primeCount right1 < primeCount left1 := by decide +kernel
def left2 : List Col := [
  (23643362857,4463,0,0),
  (26183376587,0,4973,0),
  (23402796617,5237,0,0),
  (23531959369,0,6029,0),
  (20811158237,7669,0,0),
  (21326364469,14081,0,0),
  (26190819449,0,0,19249),
  (22549379449,16453,0,0),
  (24358289797,21803,0,0),
  (24187605859,34939,0,0),
  (22689568927,0,50893,0),
  (26086933199,62971,0,0),
  (21205436977,56911,0,0),
  (25767705167,0,0,99439),
  (23034299797,101449,0,0),
  (23329505729,0,159437,0),
  (25016843779,0,157103,0),
  (26930483977,110647,0,0),
  (23148560689,70001,0,0),
  (21854364859,51991,0,0),
  (23043775319,30553,0,0),
  (24083049229,0,23981,0),
  (21606200939,17669,0,0),
  (22622065769,0,0,22027),
  (23953983769,13381,0,0),
  (22776670247,0,11093,0),
  (26437667209,7109,0,0),
  (26948568617,6653,0,0),
  (27379005679,0,0,7013),
  (23122242277,6983,0,0),
  (24201202877,4391,0,0),
  (20748092597,0,0,0)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkleft2 : (left2.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndleft2 : increases (sorted left2) = true := by decide +kernel
def right2 : List Col := [
  (27268537969,0,0,4463),
  (26345158747,4973,0,0),
  (20969999537,0,0,5237),
  (26942039489,6029,0,0),
  (24856460927,0,0,7669),
  (24264091909,0,0,14081),
  (22179984899,0,19249,0),
  (27334177439,0,16453,0),
  (22908162197,0,21803,0),
  (25086678257,0,0,34939),
  (21285119329,0,0,50893),
  (22755698659,0,0,62971),
  (23576463059,56911,0,0),
  (23104529869,0,0,99439),
  (26570477057,0,0,101449),
  (22253511557,0,0,159437),
  (24754820897,0,0,190063),
  (24290318669,0,0,157103),
  (22642608179,0,0,110647),
  (22451281547,0,70001,0),
  (25265670389,0,0,51991),
  (25620555599,0,0,30553),
  (22351141409,0,23981,0),
  (22360487329,0,17669,0),
  (25484474419,0,0,22027),
  (21939272629,0,0,13381),
  (27306631189,0,0,11093),
  (21822068399,0,7109,0),
  (25257600919,0,0,6653),
  (23221578847,7013,0,0),
  (24539995097,0,0,6983),
  (27011508829,0,0,4391)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkright2 : (right2.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndright2 : increases (sorted right2) = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem flen2 : (left2.flatMap items).length = (right2.flatMap items).length := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fvis2 : ranking (seen left2) = ranking (seen right2) := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fprime2 : primeCount right2 < primeCount left2 := by decide +kernel
def left3 : List Col := [
  (24628006867,0,31081,0),
  (21707672627,0,33851,0),
  (23566041067,0,40031,0),
  (22987698319,0,48859,0),
  (27114381067,51631,0,0),
  (26112386777,0,64223,0),
  (24060251947,0,54907,0),
  (23386993589,0,0,62969),
  (23510559577,0,0,58579),
  (26650962077,0,0,37483),
  (23865069289,31267,0,0),
  (21199242289,4441,0,0),
  (22218067799,4703,0,0),
  (25475966587,0,5393,0),
  (26341240459,0,6481,0),
  (21939366629,0,7433,0),
  (20832185749,7867,0,0),
  (23721093167,0,13697,0),
  (26015536489,14939,0,0),
  (23423235067,0,11467,0),
  (20939604877,0,12697,0),
  (25057120289,12161,0,0),
  (22785188087,19259,0,0),
  (24378223409,21323,0,0),
  (21544252417,33547,0,0),
  (20771563027,62003,0,0),
  (21131017727,111857,0,0),
  (21728500747,101719,0,0),
  (21636419359,0,0,130477),
  (22022462467,105557,0,0),
  (21840636127,0,92227,0),
  (27487263379,116639,0,0),
  (22319605817,69491,0,0),
  (24779647019,0,56431,0),
  (22419682367,41177,0,0),
  (26967576589,29101,0,0),
  (25415517797,21817,0,0),
  (23622716699,12541,0,0),
  (22750097329,8941,0,0),
  (22072190267,8273,0,0),
  (21683435747,6863,0,0),
  (23181155737,0,6203,0),
  (21131941619,0,5503,0),
  (26329048439,0,4481,0)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkleft3 : (left3.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndleft3 : increases (sorted left3) = true := by decide +kernel
def right3 : List Col := [
  (27142828529,0,0,4441),
  (23723101627,31081,0,0),
  (27444401597,0,33851,4481),
  (26943856847,0,40031,0),
  (23327344637,0,0,48859),
  (24687541387,0,51631,0),
  (26753589209,0,64223,0),
  (21313035109,0,54907,0),
  (21643381979,0,0,62969),
  (20784175759,0,0,58579),
  (23968092037,37483,0,0),
  (26891937767,0,31267,0),
  (22449906887,4703,0,0),
  (25477788569,5393,0,0),
  (25048864409,0,0,6481),
  (24261314369,0,0,7433),
  (23627542867,0,7867,0),
  (25612036529,0,0,14939),
  (23852654347,13697,0,0),
  (25697283259,11467,0,0),
  (26683727677,0,12697,0),
  (26734827527,12161,0,0),
  (25735049687,0,0,19259),
  (25227092039,21323,0,0),
  (24406577197,0,0,33547),
  (25871871029,0,0,62003),
  (23525964109,0,0,111857),
  (26406707839,0,0,188911),
  (20767135159,0,101719,0),
  (27221546987,130477,0,0),
  (26005288037,0,105557,0),
  (21734307047,92227,0,0),
  (23515792889,0,0,116639),
  (25154822677,0,0,69491),
  (23751474199,0,56431,0),
  (24211135349,0,0,41177),
  (26927379239,0,29101,0),
  (27148214459,0,0,21817),
  (24936616927,0,12541,0),
  (23854400239,8941,0,0),
  (26138287037,8273,0,0),
  (26389622317,0,6863,0),
  (24707056519,0,6203,0),
  (26950943779,0,0,5503)]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem chkright3 : (right3.flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem ndright3 : increases (sorted right3) = true := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem flen3 : (left3.flatMap items).length = (right3.flatMap items).length := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fvis3 : ranking (seen left3) = ranking (seen right3) := by decide +kernel
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem fprime3 : primeCount right3 < primeCount left3 := by decide +kernel
def left : Fin 4 → List Col := ![left0,left1,left2,left3]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem leftSep : increases (ranking (serial left)) = true := by decide +kernel
def right : Fin 4 → List Col := ![right0,right1,right2,right3]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 9000 in
theorem rightSep : increases (ranking (serial right)) = true := by decide +kernel
end DN1439
