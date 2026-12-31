import Conjectures.TriangleLogSaving.Dn03.HProof
namespace DN03

def choicesBlock34 : List ℕ := [59516157342175323066967337557,61040371865358061303451588847,61040371865998429912204501297]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits34 : (choicesBlock34).all tripleTest = true := by decide +kernel

def choicesBlock35 : List ℕ := [61040371869280002079873625607,61040371869461303681634811426,61040371869572586392559121405,61040371872208437113971774870]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits35 : (choicesBlock35).all tripleTest = true := by decide +kernel

def choicesBlock36 : List ℕ := [61040371873428264651066297881,61040371867785023735818168917]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits36 : (choicesBlock36).all tripleTest = true := by decide +kernel

def choicesBlock37 : List ℕ := [61207353821855128272730298607,61207353822495496881483211057]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits37 : (choicesBlock37).all tripleTest = true := by decide +kernel

def choicesBlock38 : List ℕ := [61207353825777069049152335367,61207353825958370650913521186,61207353826069653361837831165]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits38 : (choicesBlock38).all tripleTest = true := by decide +kernel

def choicesBlock39 : List ℕ := [61207353828705504083250484630,61207353829925331620345007641,61207353824282090705096878677]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits39 : (choicesBlock39).all tripleTest = true := by decide +kernel

def choicesBlock40 : List ℕ := [61543979766039795162971871471,61543979766680163771724783921,61543979769961735939393908231,61543979770143037541155094050,61543979770254320252079404029]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits40 : (choicesBlock40).all tripleTest = true := by decide +kernel

def choicesBlock41 : List ℕ := [61543979772890170973492057494,61543979774109998510586580505,61543979768466757595338451541,61823493041045755089807972591]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits41 : (choicesBlock41).all tripleTest = true := by decide +kernel

def choicesBlock42 : List ℕ := [61823493041686123698560885041,61823493044967695866230009351,61823493045148997467991195170,61823493045260280178915505149,61823493047896130900328158614]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits42 : (choicesBlock42).all tripleTest = true := by decide +kernel

def choicesBlock43 : List ℕ := [61823493049115958437422681625,61823493043472717522174552661,55655799160138214598209344355,55655799160138214599952661906]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits43 : (choicesBlock43).all tripleTest = true := by decide +kernel

def choicesBlock44 : List ℕ := [55655799160303873824412846920,55655799166781066544482182549,55655799169019102210814625784,55655799171713063692907652260,55655799161474398633576093520]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits44 : (choicesBlock44).all tripleTest = true := by decide +kernel

def choicesBlock45 : List ℕ := [55827194426367940282873975651,55827194426367940284617293202,55827194426533599509077478216]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits45 : (choicesBlock45).all tripleTest = true := by decide +kernel

def choicesBlock46 : List ℕ := [55827194433010792229146813845,55827194435248827895479257080,55827194437942789377572283556]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits46 : (choicesBlock46).all tripleTest = true := by decide +kernel

def choicesBlock47 : List ℕ := [55827194427704124318240724816,57282677195215738405623862115,57282677195215738407367179666,57282677195381397631827364680,57282677201858590351896700309]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits47 : (choicesBlock47).all tripleTest = true := by decide +kernel

def choicesBlock48 : List ℕ := [57282677204096626018229143544,57282677206790587500322170020,57282677196551922440990611280,57774021091694715722814624611]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits48 : (choicesBlock48).all tripleTest = true := by decide +kernel

def choicesBlock49 : List ℕ := [57774021091694715724557942162,57774021091860374949018127176,57774021098337567669087462805]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits49 : (choicesBlock49).all tripleTest = true := by decide +kernel

def choicesBlock50 : List ℕ := [57774021100575603335419906040,57774021103269564817512932516,57774021093030899758181373776]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits50 : (choicesBlock50).all tripleTest = true := by decide +kernel

def part2 : List ℕ :=
  choicesBlock34 ++ choicesBlock35 ++ choicesBlock36 ++ choicesBlock37 ++ choicesBlock38 ++ choicesBlock39 ++ choicesBlock40 ++ choicesBlock41 ++ choicesBlock42 ++ choicesBlock43 ++ choicesBlock44 ++ choicesBlock45 ++ choicesBlock46 ++ choicesBlock47 ++ choicesBlock48 ++ choicesBlock49 ++ choicesBlock50

set_option maxHeartbeats 8000000 in
theorem checkPart2 : part2.all tripleTest = true := by
  simp only [part2, List.all_append, hits34, hits35, hits36, hits37, hits38, hits39, hits40, hits41, hits42, hits43, hits44, hits45, hits46, hits47, hits48, hits49, hits50, Bool.and_self]

end DN03
