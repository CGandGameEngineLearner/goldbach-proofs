import Conjectures.TriangleLogSaving.Ox02.Dry
namespace OX2
open F F.Entry F.Probe Finset
open scoped Classical
noncomputable section

def vecA : ℕ := 0x80000080000080000080110780000080316b7fce95808c5c80184b7feef97ff5f97fdffd800a077f6e187fcd108020037f73a4802c4f7ff6ef8000008009118000007fd3b17ff7de7fba6b8045958091e87fe7b57fef9180b5fc8008227f9b3a7f73a48065997f9a677faf847ff47a7feef980590d7fde27800000800000802003806dbe801f948091e87fff0a8011078032f08018b1800000800a078000008000008000008000007fce958064c67ff5f98009117f73a47ff6ef808c5c8032f07fd3b1800b867fdffd7feef97f6e187f9a67802c4f80316b8008227fe7b580110780000080184b7f4a04800a07805abf7ff7de8021d98065997fcd10802003808c5c7f924280507c8000008000008009118045957fba6b8000008000008091e880106f7f73a47fe74f7fdffd800000808c5c7f6e187fa6f38032f07fce958000f67ff6ef7fcd107fd3b17f9a678065997f8ae17fdfb37f4a048037d580459580507c7ff798800822807d2c8000008000007fbb66803a937fba6b7fba6b7fee8a8043d980106f7ff7de7fe7b580184b8040fe8021d97fceb87fd5c27fa6f38064c6808c5c7fd5477fbb50800b867fe8c37fe74f7f92427fbc96808edb7f4e0c8023997f60be8089017fad5480000080a2e38005fb808dc17fbed77f3bed802037800a9f80b50180000080d2c77ff00e7fe7b57f8e65802cbe8000f67ffc567fce4a
def vecB : ℕ := 0x8000008000007dd8e4819df97cc556755e528767045b962b7bb3bd7b275d758f6b6b3ba486225d82cdba8ec8818e4f089df4817d70bf908b927763906a12a878771e7c19ed61e9dc739578881c507b0b2a7ffe0b7fc831738f2c98b45e9341a99df4816c618b8f503d7f06f3816de57f759573e2b0a004457a9e3a7bb1c895d7ea5dbd479e36d17e45d447f3df85ec316ac22b61a03a89affe8b842381138e833aaa889c70844e388bb53c6dd1e57af1317087fca57d639700e6631f0d724b0d83a2cf7fa5a972c4867f759586086494b20384f9a179ac8a9f29b2855fd185ec318675548115838d84628b84236026a6685f30610f4971c35196516395d7ea631f0da35647820c9b81138e81138e7087fc8d7e1678f73e844e388561c67e45d4814b5da57d639f735472c486833aaa631f0d8608648d30de724b0d8bb53cb91faf9700e696516383a2cf94b20371c351b40f4a7adc168d84627aef4c8d7e16820c9b7f0e9c9f29b273b3e489affe889c707d876072a64578f73e7281ea9bfb7b75fc9b814b5d685f30855fd181158381aa25610f49c234497460f78d30de6dd1e5631f0d77d6e08de6d67fa5a95cfa8f9f7354a3564776e0f293ca418a32736b2c34a297cf61c0a05976f286755430784d7717ff67be1798625b8ccaa1630aec6e89895d0e768561c66f0e97562bae70ec4786de16573adbb91faf88c0ed75f5ab
def vecC : ℕ := 0x8000008000008000008001538000007fed548012ac7fdc617fed2d7ffead8009ea8007de7ff6168029c980054a7ff82280239f7ff1538004e18000007ffb1f800000800ead800a818013e87fec187fd6378012d38007c37fd0c07ff57f800e2480239f7fe4e4801b1c8012d97ff1357ffead7fdfd18001ee8000008000007ff8227fdc61800a467fd6378005098001537ffab68002fc8000007ff6168000008000008000008000008012ac7ff1dc8009ea7ffb1f80239f8004e17fdc617ffab6800ead800ecb8007de7ffead8029c9801b1c7ff1537fed547ff57f8012d38001538000007fed2d802f407ff6167ffbc6800a817ffe127fe4e480054a7ff8227fdc6180239f7fed278000008000007ffb1f7fec188013e88000008000007fd6377ff83d80239f7ffd048007de8000007fdc618029c980202f7ffab68012ac7ffaf78004e180054a800ead801b1c7fe4e48015347ff558802f4080001e7fec187fed278009f27ff57f7fd2598000008000008021807fe86a8013e88013e88001827ff76c7ff83d800a818012d37fed2d7fdd407ffe127ffbfd7ffe8f80202f7ff1dc7fdc618008bb802233800ecb800e6b7ffd0480239f7ff6707fd813803afc8004b58025b17fc90f801db08000007fcf927ff7017fd48380063280376d800b5b7fff2c7fc3288000007fbd7f7ffeeb8012d38034717fee7e7ffaf77fe625800ecb
def vecD : ℕ := 0x8000008000008000007fd0f18000007ef068810f987d98377ec257802f0f8124f38179067edb0d83e06a802e197e86fa8267c97eb0f9803f628000007fc09e800000814f078121f681fc407e03c07c1f96813da98039cd7c4c007ede0a81032b8267c97d6e9d82916380b5157e9bab802f0f7df15a7f78018000008000007e86fa7eabc57f1a6f7c1f9680e5917fd0f17fd1e780844a8000007edb0d800000800000800000800000810f987efcd58124f37fc09e8267c9803f627d98377fd1e7814f07816455817906802f0f83e06a8291637eb0f97ef0687ede0a813da97fd0f18000007ec25783b4007edb0d8021c88121f68087ff7d6e9d802e197e86fa7d983781543b7f4aeb8000008000007fc09e7e03c081fc408000008000007c1f967fc6338267c97f7bb68179068000007d983783e06a820ea67fd1e7810f987f1a6f803f62802e19814f078291637d6e9d8021b480101283b40080154e7e03c07f4aeb7f936c7ede0a7c5df68000008000008230d67ef41d81fc4081fc407f9fa77fe66b7fc6338121f6813da97ec2577cdc9b8087ff7ef80d8019c1820ea67efcd57d98378047a681fb508164558246157f7bb681543b7f86207c3c638427a37f934c8252257d0abc83dc508000007d379b7f16c77d32bf7f7bf1844553810b327f7ee17bbb908000007b3ab1811bfa813da983d0587f40617f1a6f7d97cf8277e3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private lemma tableB : ∀ i ∈ I \ L,
    dot vecA (F.code i) = (if i = 2 then 15676 else if i = 11 then -15676 else 0) ∧
    dot vecB (F.code i) = (if i = 11 then 2821680 else 0) ∧
    dot vecC (F.code i) = (if i = 146 then 7838 else 0) ∧
    dot vecD (F.code i) = (if i = 127 then 141084 else 0) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma oldEval {i : ℕ} (hi : i ∈ I \ L) :
    lin (r i) (dir vecA) = (if i = 2 then 15676 else if i = 11 then -15676 else 0) ∧
    lin (r i) (dir vecB) = (if i = 11 then 2821680 else 0) ∧
    lin (r i) (dir vecC) = (if i = 146 then 7838 else 0) ∧
    lin (r i) (dir vecD) = (if i = 127 then 141084 else 0) := by
  have e : r i = paint (F.code i) := rfl
  obtain ⟨a,b,c,d⟩ := tableB i hi
  rw [e,lin_dot,lin_dot,lin_dot,lin_dot,a,b,c,d]
  all_goals try push_cast
  all_goals try split_ifs
  all_goals norm_num

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private lemma tableD : ∀ i ∈ List.range 4777, chosen i →
    safe 171 (extra i) = true ∧ proj vecD i = 0 ∧
    (color i = 0 → proj vecA i = 0 ∧ dot vecB (extra i) ≠ 0 ∧ proj vecC i = 0) ∧
    (Request.check (extra i) corner = true → proj vecA i ≠ 0 ∧ proj vecC i ≠ 0) := by
  unfold chosen
  decide +kernel

private lemma evaluate {t i : ℕ} (ht : dot t 0 = 0) (hi : safe 171 (extra i) = true) :
    lin (paint (extra i)) (dir t) = (proj t i : ℝ) := score_ok ht 171 _ hi

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma dryEval {X : Finset ℕ} {i : ℕ} (hx : Axis X i) (h : chosen i) :
    lin X (dir vecD) = 0 ∧
    (color i = 0 → lin X (dir vecA) = 0 ∧ lin X (dir vecB) ≠ 0 ∧ lin X (dir vecC) = 0) ∧
    (Request.check (extra i) corner = true → lin X (dir vecA) ≠ 0 ∧ lin X (dir vecC) ≠ 0) := by
  obtain ⟨s,d,h0,h1⟩ := tableD i (List.mem_range.mpr hx.1) h
  have a := evaluate (t := vecA) (by decide +kernel) s
  have c := evaluate (t := vecC) (by decide +kernel) s
  have z := evaluate (t := vecD) (by decide +kernel) s
  simp only [ne_eq,flip_at hx,a,c,z,lin_dot vecB,Int.cast_eq_zero]
  exact ⟨d,h0,h1⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma witness127 {H : Finset (Finset ℕ)} (hh : H ∈ best) :
    ∃ d : ℕ → ℝ, (∀ C ∈ B, C ≠ r 127 → lin C d = 0) ∧ lin (r 127) d ≠ 0 ∧
      ∀ C ∈ H, C ∉ act H → lin C d = 0 := by
  refine ⟨dir vecD,?_,?_,?_⟩
  · intro C hC ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    rw [(oldEval hi).2.2.2,if_neg (show i ≠ 127 from fun e => ne (congrArg r e))]
  · rw [(oldEval (i := 127) (by decide)).2.2.2,if_pos rfl]
    norm_num
  · intro C hC hn
    obtain ⟨i,hx,h⟩ := (dry_rows hh).1 C hC hn
    exact (dryEval hx h).1

end
end OX2
