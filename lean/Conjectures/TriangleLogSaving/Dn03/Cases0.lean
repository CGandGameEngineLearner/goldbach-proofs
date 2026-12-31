import Conjectures.TriangleLogSaving.Dn03.HProof
namespace DN03

def choicesBlock0 : List ℕ := [52329556996306350618684090852,52329556998068748141076026156,52329557001962231882822378042,52329557005631504174626579966]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits0 : (choicesBlock0).all tripleTest = true := by decide +kernel

def choicesBlock1 : List ℕ := [52329557007772390858182640075,52329557008225966954570887445,52329556996710431465383146281,52329556996821553394519212636,52329556998709539311795895852]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits1 : (choicesBlock1).all tripleTest = true := by decide +kernel

def choicesBlock2 : List ℕ := [52329556999362216670560298812,52329557000708853282217926505,52329556997374777483273407406]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits2 : (choicesBlock2).all tripleTest = true := by decide +kernel

def choicesBlock3 : List ℕ := [52880061703958538870796249572,52880061705720936393188184876]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits3 : (choicesBlock3).all tripleTest = true := by decide +kernel

def choicesBlock4 : List ℕ := [52880061709614420134934536762,52880061713283692426738738686,52880061715424579110294798795]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits4 : (choicesBlock4).all tripleTest = true := by decide +kernel

def choicesBlock5 : List ℕ := [52880061715878155206683046165,52880061704362619717495305001,52880061704473741646631371356,52880061706361727563908054572]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits5 : (choicesBlock5).all tripleTest = true := by decide +kernel

def choicesBlock6 : List ℕ := [52880061707014404922672457532,52880061708361041534330085225,52880061705026965735385566126,52892939007061514034588346852]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits6 : (choicesBlock6).all tripleTest = true := by decide +kernel

def choicesBlock7 : List ℕ := [52892939008823911556980282156,52892939012717395298726634042,52892939016386667590530835966,52892939018527554274086896075]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits7 : (choicesBlock7).all tripleTest = true := by decide +kernel

def choicesBlock8 : List ℕ := [52892939018981130370475143445,52892939007465594881287402281,52892939007576716810423468636,52892939009464702727700151852]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits8 : (choicesBlock8).all tripleTest = true := by decide +kernel

def choicesBlock9 : List ℕ := [52892939010117380086464554812,52892939011464016698122182505,52892939008129940899177663406,58549535844476535514588178916,58549535846238933036980114220]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits9 : (choicesBlock9).all tripleTest = true := by decide +kernel

def choicesBlock10 : List ℕ := [58549535850132416778726466106,58549535853801689070530668030,58549535855942575754086728139,58549535856396151850474975509,58549535844880616361287234345]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits10 : (choicesBlock10).all tripleTest = true := by decide +kernel

def choicesBlock11 : List ℕ := [58549535844991738290423300700,58549535846879724207699983916,58549535847532401566464386876,58549535848879038178122014569,58549535845544962379177495470]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits11 : (choicesBlock11).all tripleTest = true := by decide +kernel

def choicesBlock12 : List ℕ := [59440242803480448875132807652,59440242805242846397524742956]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits12 : (choicesBlock12).all tripleTest = true := by decide +kernel

def choicesBlock13 : List ℕ := [59440242809136330139271094842,59440242812805602431075296766,59440242814946489114631356875]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits13 : (choicesBlock13).all tripleTest = true := by decide +kernel

def choicesBlock14 : List ℕ := [59440242815400065211019604245,59440242803884529721831863081,59440242803995651650967929436,59440242805883637568244612652]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits14 : (choicesBlock14).all tripleTest = true := by decide +kernel

def choicesBlock15 : List ℕ := [59440242806536314927009015612,59440242807882951538666643305,59440242804548875739722124206,60060365431033096606495992292]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits15 : (choicesBlock15).all tripleTest = true := by decide +kernel

def choicesBlock16 : List ℕ := [60060365432795494128887927596,60060365436688977870634279482]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits16 : (choicesBlock16).all tripleTest = true := by decide +kernel

def part0 : List ℕ :=
  choicesBlock0 ++ choicesBlock1 ++ choicesBlock2 ++ choicesBlock3 ++ choicesBlock4 ++ choicesBlock5 ++ choicesBlock6 ++ choicesBlock7 ++ choicesBlock8 ++ choicesBlock9 ++ choicesBlock10 ++ choicesBlock11 ++ choicesBlock12 ++ choicesBlock13 ++ choicesBlock14 ++ choicesBlock15 ++ choicesBlock16

set_option maxHeartbeats 8000000 in
theorem checkPart0 : part0.all tripleTest = true := by
  simp only [part0, List.all_append, hits0, hits1, hits2, hits3, hits4, hits5, hits6, hits7, hits8, hits9, hits10, hits11, hits12, hits13, hits14, hits15, hits16, Bool.and_self]

end DN03
