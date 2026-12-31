import Conjectures.TriangleLogSaving.Dn03.HProof
namespace DN03

def choicesBlock86 : List ℕ := [57656296382187476022784690361,57656296380616678343442439867,58273524335943468019272975812]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits86 : (choicesBlock86).all tripleTest = true := by decide +kernel

def choicesBlock87 : List ℕ := [58273524336456947208721036331,58273524338327166452576461207,58273524343326607275629768607,58273524345735856186400003827]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits87 : (choicesBlock87).all tripleTest = true := by decide +kernel

def choicesBlock88 : List ℕ := [58273524333670136585850004260,58273524334397232995555630291,58273524334618296898286233402]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits88 : (choicesBlock88).all tripleTest = true := by decide +kernel

def choicesBlock89 : List ℕ := [58273524334618296898694700562,58273524334618296900632636662,58273524338391181644993036121]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits89 : (choicesBlock89).all tripleTest = true := by decide +kernel

def choicesBlock90 : List ℕ := [58273524338910207853561759256,58273524341665195621224891882,58273524346660077251308292281]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits90 : (choicesBlock90).all tripleTest = true := by decide +kernel

def choicesBlock91 : List ℕ := [58273524345089279571966041787,59243873599852608324736452036,59243873600366087514184512555]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits91 : (choicesBlock91).all tripleTest = true := by decide +kernel

def choicesBlock92 : List ℕ := [59243873602236306758039937431,59243873607235747581093244831,59243873609644996491863480051,59243873597579276891313480484,59243873598306373301019106515,59243873598527437203749709626]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits92 : (choicesBlock92).all tripleTest = true := by decide +kernel

def choicesBlock93 : List ℕ := [59243873598527437204158176786,59243873598527437206096112886,59243873602300321950456512345,59243873602819348159025235480]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits93 : (choicesBlock93).all tripleTest = true := by decide +kernel

def choicesBlock94 : List ℕ := [59243873605574335926688368106,59243873610569217556771768505,59243873608998419877429518011,58856204405829697509051288076,58856204406812768881163861146]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits94 : (choicesBlock94).all tripleTest = true := by decide +kernel

def choicesBlock95 : List ℕ := [58856204409007207725046653915,58856204409744625699940426482,58856204409768735171875098700,58856204411169526042779594710]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits95 : (choicesBlock95).all tripleTest = true := by decide +kernel

def choicesBlock96 : List ℕ := [58856204415128515053943481256,58856204415786184841260046671,58856204405208669354268291471]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits96 : (choicesBlock96).all tripleTest = true := by decide +kernel

def choicesBlock97 : List ℕ := [58856204406589318133767014540,58985231540759064496045771276,58985231541742135868158344346]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits97 : (choicesBlock97).all tripleTest = true := by decide +kernel

def choicesBlock98 : List ℕ := [58985231543936574712041137115,58985231544673992686934909682,58985231544698102158869581900]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits98 : (choicesBlock98).all tripleTest = true := by decide +kernel

def choicesBlock99 : List ℕ := [58985231546098893029774077910,58985231550057882040937964456,58985231550715551828254529871]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits99 : (choicesBlock99).all tripleTest = true := by decide +kernel

def choicesBlock100 : List ℕ := [58985231540138036341262774671,58985231541518685120761497740]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits100 : (choicesBlock100).all tripleTest = true := by decide +kernel

def choicesBlock101 : List ℕ := [59160954210234297630714448396,59160954211217369002827021466,59160954213411807846709814235]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits101 : (choicesBlock101).all tripleTest = true := by decide +kernel

def choicesBlock102 : List ℕ := [59160954214149225821603586802,59160954214173335293538259020,59160954215574126164442755030]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits102 : (choicesBlock102).all tripleTest = true := by decide +kernel

def part5 : List ℕ :=
  choicesBlock86 ++ choicesBlock87 ++ choicesBlock88 ++ choicesBlock89 ++ choicesBlock90 ++ choicesBlock91 ++ choicesBlock92 ++ choicesBlock93 ++ choicesBlock94 ++ choicesBlock95 ++ choicesBlock96 ++ choicesBlock97 ++ choicesBlock98 ++ choicesBlock99 ++ choicesBlock100 ++ choicesBlock101 ++ choicesBlock102

set_option maxHeartbeats 8000000 in
theorem checkPart5 : part5.all tripleTest = true := by
  simp only [part5, List.all_append, hits86, hits87, hits88, hits89, hits90, hits91, hits92, hits93, hits94, hits95, hits96, hits97, hits98, hits99, hits100, hits101, hits102, Bool.and_self]

end DN03
