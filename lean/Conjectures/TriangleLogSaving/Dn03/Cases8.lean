import Conjectures.TriangleLogSaving.Dn03.HProof
namespace DN03

def choicesBlock138 : List ℕ := [60764609995882854725650564590,60764609995882854727893173545,60764610000990597448111893550,60764609990390125242704654900,60764609990611280502603831616,60764609991502754606719243026]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits138 : (choicesBlock138).all tripleTest = true := by decide +kernel

def choicesBlock139 : List ℕ := [60764609992351483134823901235,60764609992887382160189551655,60764609992887382157721065945,60764609992887382160496429044,60764610001420284399803938156]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits139 : (choicesBlock139).all tripleTest = true := by decide +kernel

def choicesBlock140 : List ℕ := [60764609991751390197463170044,60764609997061470929601886100,61242291563168833401403202710,61242291564709148283954781854]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits140 : (choicesBlock140).all tripleTest = true := by decide +kernel

def choicesBlock141 : List ℕ := [61242291567907562888541091111,61242291568646029639198744324,61242291568646029636989819284,61242291569618056095370659310]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits141 : (choicesBlock141).all tripleTest = true := by decide +kernel

def choicesBlock142 : List ℕ := [61242291569618056097613268265,61242291574725798817831988270,61242291564125326612424749620,61242291564346481872323926336,61242291565237955976439337746,61242291566086684504543995955]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits142 : (choicesBlock142).all tripleTest = true := by decide +kernel

def choicesBlock143 : List ℕ := [61242291566622583529909646375,61242291566622583527441160665,61242291566622583530216523764,61242291575155485769524032876,61242291565486591567183264764]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits143 : (choicesBlock143).all tripleTest = true := by decide +kernel

def choicesBlock144 : List ℕ := [61242291570796672299321980820,61710764817410344142309416086,61710764818950659024860995230]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits144 : (choicesBlock144).all tripleTest = true := by decide +kernel

def choicesBlock145 : List ℕ := [61710764822149073629447304487,61710764822887540380104957700]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits145 : (choicesBlock145).all tripleTest = true := by decide +kernel

def choicesBlock146 : List ℕ := [61710764822887540377896032660,61710764823859566836276872686]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits146 : (choicesBlock146).all tripleTest = true := by decide +kernel

def choicesBlock147 : List ℕ := [61710764823859566838519481641,61710764828967309558738201646,61710764818366837353330962996]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits147 : (choicesBlock147).all tripleTest = true := by decide +kernel

def choicesBlock148 : List ℕ := [61710764818587992613230139712,61710764819479466717345551122]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits148 : (choicesBlock148).all tripleTest = true := by decide +kernel

def choicesBlock149 : List ℕ := [61710764820328195245450209331,61710764820864094270815859751,61710764820864094268347374041]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits149 : (choicesBlock149).all tripleTest = true := by decide +kernel

def choicesBlock150 : List ℕ := [61710764820864094271122737140,61710764829396996510430246252]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits150 : (choicesBlock150).all tripleTest = true := by decide +kernel

def choicesBlock151 : List ℕ := [61710764819728102308089478140,61710764825038183040228194196,59980699460046662495325787064,59980699460399649302516573650,59980699464451857315201923144,59980699464620922947769578454]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits151 : (choicesBlock151).all tripleTest = true := by decide +kernel

def choicesBlock152 : List ℕ := [59980699465122656839231504350,59980699466638631177761923661,59980699472850930585233673650,59980699459102986631731489511,59980699460783579522817083486,59980699460783579523354746386,59980699460783579525292682486]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits152 : (choicesBlock152).all tripleTest = true := by decide +kernel

def choicesBlock153 : List ℕ := [59980699468271155183366816316,59980699469070249069115056770,59980699463484168953111218625,60144696475098186227219305400]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits153 : (choicesBlock153).all tripleTest = true := by decide +kernel

def choicesBlock154 : List ℕ := [60144696475451173034410091986,60144696479503381047095441480,60144696479672446679663096790]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits154 : (choicesBlock154).all tripleTest = true := by decide +kernel

def part8 : List ℕ :=
  choicesBlock138 ++ choicesBlock139 ++ choicesBlock140 ++ choicesBlock141 ++ choicesBlock142 ++ choicesBlock143 ++ choicesBlock144 ++ choicesBlock145 ++ choicesBlock146 ++ choicesBlock147 ++ choicesBlock148 ++ choicesBlock149 ++ choicesBlock150 ++ choicesBlock151 ++ choicesBlock152 ++ choicesBlock153 ++ choicesBlock154

set_option maxHeartbeats 8000000 in
theorem checkPart8 : part8.all tripleTest = true := by
  simp only [part8, List.all_append, hits138, hits139, hits140, hits141, hits142, hits143, hits144, hits145, hits146, hits147, hits148, hits149, hits150, hits151, hits152, hits153, hits154, Bool.and_self]

end DN03
