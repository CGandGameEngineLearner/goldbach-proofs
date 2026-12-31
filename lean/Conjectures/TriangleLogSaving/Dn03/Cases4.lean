import Conjectures.TriangleLogSaving.Dn03.HProof
namespace DN03

def choicesBlock69 : List ℕ := [61387105536682814969633433931,61387105537893018363160355746,61387105537893018363093307006]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits69 : (choicesBlock69).all tripleTest = true := by decide +kernel

def choicesBlock70 : List ℕ := [61387105537933348982284719616,61387105542756693548580537280,61387105543166949367225597326]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits70 : (choicesBlock70).all tripleTest = true := by decide +kernel

def choicesBlock71 : List ℕ := [61387105544324157109752006416,61387105546125933213764391106,61387105534091481301705810051,61387105534405372762813805566]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits71 : (choicesBlock71).all tripleTest = true := by decide +kernel

def choicesBlock72 : List ℕ := [61387105535407068374231812135,61953491503924282205659084132,61953491507476661617470597451]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits72 : (choicesBlock72).all tripleTest = true := by decide +kernel

def choicesBlock73 : List ℕ := [61953491508686865010997519266,61953491508686865010930470526]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits73 : (choicesBlock73).all tripleTest = true := by decide +kernel

def choicesBlock74 : List ℕ := [61953491508727195630121883136,61953491513550540196417700800]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits74 : (choicesBlock74).all tripleTest = true := by decide +kernel

def choicesBlock75 : List ℕ := [61953491513960796015062760846,61953491515118003757589169936,61953491516919779861601554626]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits75 : (choicesBlock75).all tripleTest = true := by decide +kernel

def choicesBlock76 : List ℕ := [61953491504885327949542973571,61953491505199219410650969086,61953491506200915022068975655,62101918065025045474062775652]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits76 : (choicesBlock76).all tripleTest = true := by decide +kernel

def choicesBlock77 : List ℕ := [62101918068577424885874288971,62101918069787628279401210786]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits77 : (choicesBlock77).all tripleTest = true := by decide +kernel

def choicesBlock78 : List ℕ := [62101918069787628279334162046,62101918069827958898525574656]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits78 : (choicesBlock78).all tripleTest = true := by decide +kernel

def choicesBlock79 : List ℕ := [62101918074651303464821392320,62101918075061559283466452366,62101918076218767025992861456]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits79 : (choicesBlock79).all tripleTest = true := by decide +kernel

def choicesBlock80 : List ℕ := [62101918078020543130005246146,62101918065986091217946665091,62101918066299982679054660606,62101918067301678290472667175]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits80 : (choicesBlock80).all tripleTest = true := by decide +kernel

def choicesBlock81 : List ℕ := [57656296371470866790749373892,57656296371984345980197434411]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits81 : (choicesBlock81).all tripleTest = true := by decide +kernel

def choicesBlock82 : List ℕ := [57656296373854565224052859287,57656296378854006047106166687,57656296381263254957876401907]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits82 : (choicesBlock82).all tripleTest = true := by decide +kernel

def choicesBlock83 : List ℕ := [57656296369197535357326402340,57656296369924631767032028371,57656296370145695669762631482]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits83 : (choicesBlock83).all tripleTest = true := by decide +kernel

def choicesBlock84 : List ℕ := [57656296370145695670171098642,57656296370145695672109034742]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits84 : (choicesBlock84).all tripleTest = true := by decide +kernel

def choicesBlock85 : List ℕ := [57656296373918580416469434201,57656296374437606625038157336,57656296377192594392701289962]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits85 : (choicesBlock85).all tripleTest = true := by decide +kernel

def part4 : List ℕ :=
  choicesBlock69 ++ choicesBlock70 ++ choicesBlock71 ++ choicesBlock72 ++ choicesBlock73 ++ choicesBlock74 ++ choicesBlock75 ++ choicesBlock76 ++ choicesBlock77 ++ choicesBlock78 ++ choicesBlock79 ++ choicesBlock80 ++ choicesBlock81 ++ choicesBlock82 ++ choicesBlock83 ++ choicesBlock84 ++ choicesBlock85

set_option maxHeartbeats 8000000 in
theorem checkPart4 : part4.all tripleTest = true := by
  simp only [part4, List.all_append, hits69, hits70, hits71, hits72, hits73, hits74, hits75, hits76, hits77, hits78, hits79, hits80, hits81, hits82, hits83, hits84, hits85, Bool.and_self]

end DN03
