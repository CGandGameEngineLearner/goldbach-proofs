import Conjectures.TriangleLogSaving.Dn03.HProof
namespace DN03

def choicesBlock17 : List ℕ := [60060365440358250162438481406,60060365442499136845994541515,60060365442952712942382788885]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits17 : (choicesBlock17).all tripleTest = true := by decide +kernel

def choicesBlock18 : List ℕ := [60060365431437177453195047721,60060365431548299382331114076,60060365433436285299607797292]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits18 : (choicesBlock18).all tripleTest = true := by decide +kernel

def choicesBlock19 : List ℕ := [60060365434088962658372200252,60060365435435599270029827945,60060365432101523471085308846]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits19 : (choicesBlock19).all tripleTest = true := by decide +kernel

def choicesBlock20 : List ℕ := [61657553431523984890584558052,61657553433286382412976493356,61657553437179866154722845242]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits20 : (choicesBlock20).all tripleTest = true := by decide +kernel

def choicesBlock21 : List ℕ := [61657553440849138446527047166,61657553442990025130083107275,61657553443443601226471354645]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits21 : (choicesBlock21).all tripleTest = true := by decide +kernel

def choicesBlock22 : List ℕ := [61657553431928065737283613481,61657553432039187666419679836,61657553433927173583696363052]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits22 : (choicesBlock22).all tripleTest = true := by decide +kernel

def choicesBlock23 : List ℕ := [61657553434579850942460766012,61657553435926487554118393705,61657553432592411755173874606]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits23 : (choicesBlock23).all tripleTest = true := by decide +kernel

def choicesBlock24 : List ℕ := [52575758020357949602797689071,52575758020998318211550601521,52575758024279890379219725831,52575758024461191980980911650,52575758024572474691905221629]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits24 : (choicesBlock24).all tripleTest = true := by decide +kernel

def choicesBlock25 : List ℕ := [52575758027208325413317875094,52575758028428152950412398105]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits25 : (choicesBlock25).all tripleTest = true := by decide +kernel

def choicesBlock26 : List ℕ := [52575758022784912035164269141,57923375344079477876915673327,57923375344719846485668585777]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits26 : (choicesBlock26).all tripleTest = true := by decide +kernel

def choicesBlock27 : List ℕ := [57923375348001418653337710087,57923375348182720255098895906,57923375348294002966023205885,57923375350929853687435859350]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits27 : (choicesBlock27).all tripleTest = true := by decide +kernel

def choicesBlock28 : List ℕ := [57923375352149681224530382361,57923375346506440309282253397]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits28 : (choicesBlock28).all tripleTest = true := by decide +kernel

def choicesBlock29 : List ℕ := [58632443652103255007331064047,58632443652743623616083976497]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits29 : (choicesBlock29).all tripleTest = true := by decide +kernel

def choicesBlock30 : List ℕ := [58632443656025195783753100807,58632443656206497385514286626,58632443656317780096438596605]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits30 : (choicesBlock30).all tripleTest = true := by decide +kernel

def choicesBlock31 : List ℕ := [58632443658953630817851250070,58632443660173458354945773081,58632443654530217439697644117]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits31 : (choicesBlock31).all tripleTest = true := by decide +kernel

def choicesBlock32 : List ℕ := [59516157339748360634600757487,59516157340388729243353669937,59516157343670301411022794247,59516157343851603012783980066]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits32 : (choicesBlock32).all tripleTest = true := by decide +kernel

def choicesBlock33 : List ℕ := [59516157343962885723708290045,59516157346598736445120943510,59516157347818563982215466521]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 64000 in
private theorem hits33 : (choicesBlock33).all tripleTest = true := by decide +kernel

def part1 : List ℕ :=
  choicesBlock17 ++ choicesBlock18 ++ choicesBlock19 ++ choicesBlock20 ++ choicesBlock21 ++ choicesBlock22 ++ choicesBlock23 ++ choicesBlock24 ++ choicesBlock25 ++ choicesBlock26 ++ choicesBlock27 ++ choicesBlock28 ++ choicesBlock29 ++ choicesBlock30 ++ choicesBlock31 ++ choicesBlock32 ++ choicesBlock33

set_option maxHeartbeats 8000000 in
theorem checkPart1 : part1.all tripleTest = true := by
  simp only [part1, List.all_append, hits17, hits18, hits19, hits20, hits21, hits22, hits23, hits24, hits25, hits26, hits27, hits28, hits29, hits30, hits31, hits32, hits33, Bool.and_self]

end DN03
