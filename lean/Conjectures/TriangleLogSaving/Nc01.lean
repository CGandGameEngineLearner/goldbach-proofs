import Mathlib
import Conjectures.TriangleLogSaving.Kb01
import Conjectures.TriangleLogSaving.Ks06
import Conjectures.TriangleLogSaving.J12.Columns

namespace SingletonCuts
open Finset
open scoped Classical
def D := range 171
def permute : ℕ := 3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905
def f := fun x : ℕ => (permute / 2^(15*x)) % 32768
def allowed := fun U : Finset ℕ => U ⊆ D ∧ U.Nonempty ∧ 2*U.card < 171 ∧
  ∃ V ∈ (Finset.range 169).powerset, J12.C V = U.image f ∨ J12.C V = J12.QQ \ U.image f
noncomputable def Z := D.filter fun x => allowed {x}


theorem parity_count (S : Finset ℕ) (u : ℕ → ℕ) :
    (∑ x ∈ S, u x) % 2 = #(S.filter fun i => Odd (u i)) % 2 := by
  have h : (∑ x ∈ S, u x) % 2 = (∑ x ∈ S, u x % 2) % 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [sum_insert ha,sum_insert ha,Nat.add_mod,Nat.add_mod (u a % 2) (∑ x ∈ S, u x % 2),
        Nat.mod_mod,ih]
  rw [h]
  have e (x : ℕ) : u x % 2 = if Odd (u x) then 1 else 0 := by
    split
    · exact Nat.odd_iff.mp (by assumption)
    exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp (by assumption))
  simp only [e,sum_boole,Nat.cast_id]

/-- Both orientations of an allowed cut meet an even parity check evenly. -/
theorem excluded (S : Finset ℕ) (hS : S ⊆ J12.QQ) (hcard : S.card = 80)
    (col : ∀ j < 169, Even (∑ q ∈ S, J12.bit q j)) {x : ℕ} (h : f x ∈ S) : x ∉ Z := by
  intro hz
  obtain ⟨_,_,_,V,hv,he⟩ := (mem_filter.mp hz).2
  have hv' := mem_powerset.mp hv
  have hp : Even (∑ q ∈ S, ∑ j ∈ V, J12.bit q j) := by
    rw [sum_comm]
    refine even_sum _ fun j hj => ?_
    exact col j (mem_range.mp (hv' hj))
  have hr := Nat.even_iff.mp hp
  rw [parity_count] at hr
  have heq : (S.filter fun q => Odd (∑ j ∈ V, J12.bit q j)) = S ∩ J12.C V := by
    ext q
    simp only [mem_filter,mem_inter,J12.C]
    exact ⟨fun a => ⟨a.1,hS a.1,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩
  rw [heq] at hr
  rw [image_singleton] at he
  rcases he with he|he
  · rw [he,inter_singleton_of_mem h,card_singleton] at hr
    exact (by decide : (1:ℕ) % 2 ≠ 0) hr
  have hc : S ∩ (J12.QQ \ {f x}) = S.erase (f x) := by
    ext q
    simp only [mem_inter,mem_sdiff,mem_singleton,mem_erase]
    exact ⟨fun a => ⟨a.2.2,a.1⟩,fun a => ⟨a.2,hS a.2,a.1⟩⟩
  rw [he,hc,card_erase_of_mem h,hcard] at hr
  exact (by decide : (80-1:ℕ) % 2 ≠ 0) hr



def second : Finset ℕ := [8623,8713,8761,8821,8863,9091,9133,9337,9403,9421,9463,9601,9787,10111,10141,10333,10453,10513,10723,10771,10861,10987,11113,11161,11173,11287,11311,11383,11467,11491,11617,11701,11863,12157,12211,12253,12451,12553,12613,12637,12757,12763,12907,13177,13183,13267,13441,13693,13963,14011,14083,14197,14293,14347,14431,14593,14653,14683,14821,14827,14983,15061,15193,15271,15331,15361,15583,15661,15937,16057,16141,16183,16267,16273,16381,16417,16447,16657,16741,16811].toFinset

def singles : List ℕ := [4,8,10,13,15,17,21,23,25,28,30,31,32,42,44,49,57,58,59,71,86,90,92,95,96,98,101,103,104,110,111,113,123,124,126,127,129,133,136,137,138,139,147,149,152,154,155,158]

def lifts : List (ℕ × ℕ × Bool) := [
  (4,430150796777352550125832409502255293590934974412123,false),
  (8,414859027895353544753901013653099558078802159898035,true),
  (10,435573724540507932233938593764167499713837158051364,true),
  (13,392896123168773645249331193803296950972748901933745,false),
  (15,62917114190464605555767049962734012406214576113902,false),
  (17,71393284344264416450166914313174101197956998191199,false),
  (21,379260409639454652883951838294840719156365379848098,false),
  (23,504173154165966982737562107982890324523032630915462,true),
  (25,58651299644107765380638027465731233143720198258478,true),
  (28,493372254540536401692336135655348287416091740468843,false),
  (30,134663996981716257456049940686811418774375137371035,true),
  (31,24073761684290832336905816231518487452183258252793,true),
  (32,178983813941884562467278159452272181998076174353555,false),
  (42,418897434863194076430944911309655207924475326109281,false),
  (44,484601132898740622208784280213242537947417181279690,true),
  (49,36659740010776667568286052894504934666502710570952,false),
  (57,147924994675918381832676087907047020417729477428924,false),
  (58,97010666566010585713107486082827371561550531809700,true),
  (59,452367515603292819728076077464202884060835563670774,false),
  (71,83707398668601357251569180868950169775370951957232,false),
  (86,449480037041608483062059843775799735315095729015557,true),
  (90,397645090911682006388079323554987096477758073458414,true),
  (92,173108180151824749691874799046483007247619628315257,true),
  (95,409042285300780402875111439744164144712456255543367,false),
  (96,54189601223158854031346122927301688424789637076042,true),
  (98,529397390071064072452645188901913729098158988965281,true),
  (101,556184506451893100612026991340163051643225680363301,true),
  (103,522868854769804361851177932823416754382409119248950,false),
  (104,428384476247957768886731637192630756299710131318139,false),
  (110,463278638599919835694539483220081756249346262017082,false),
  (111,161593088267842141403769049486416462248332450999382,false),
  (113,519720883228115081353188646419640857015398615078163,true),
  (123,404954318358569128298690159621985443820477545885115,true),
  (124,73473136314307614743062949062465418409626020447468,true),
  (126,512427130816809061322821051267555421689084676046599,false),
  (127,102792491476249146520283617408642301705847901015298,true),
  (129,81912289741570061453474723459198570611906180819171,false),
  (133,521256070212589362541365249625326630106133337768217,false),
  (136,107254920562863059601473807135640096082142631843505,true),
  (137,495713713445523307141005491766650482941628203329527,true),
  (138,68569120485425120618100959142143414933753218187344,false),
  (139,397041768424953462064600141681323661614956915640831,true),
  (147,58901400863194215130707317231758315187388354435576,false),
  (149,44125277765847748944336565524485361426216478180017,false),
  (152,388154981136095694522458780459206710139430454050575,false),
  (154,152835913817054070931908639099475444732713606901788,false),
  (155,503254933249678853299510665431752151760383525946983,true),
  (158,185685797853805791761430993164836543272055979629413,false)]

open J12

set_option maxRecDepth 8192 in
theorem checks : second ⊆ QQ ∧ second.card = 80 := by rw [qq_eq]; decide +kernel

def bits (x : ℕ) := (second.filter fun q => x.testBit (QQlist.idxOf q)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem evenBits : ∀ a ∈ cols, a.1 < 169 → bits a.2 % 2 = 0 := by decide +kernel

theorem orthogonal (j : ℕ) (hj : j < 169) : Even (∑ q ∈ second, bit q j) := by
  obtain ⟨⟨j',x⟩,hm,he⟩ := List.mem_map.mp (show j ∈ cols.map Prod.fst from by
    rw [cols_keys,List.mem_range]; omega)
  change j' = j at he
  subst j'
  rw [Nat.even_iff,parity_count]
  have eq : (second.filter fun q => Odd (bit q j)) =
      second.filter fun q => x.testBit (QQlist.idxOf q) := by
    exact filter_congr fun q h => (cols_spec j x hm q (checks.1 h)).symm
  rw [eq]
  exact evenBits (j,x) hm hj

theorem included : Z ⊆ singles.toFinset := by
  have h : ∀ x ∈ D, x ∈ singles.toFinset ∨ f x ∈ SS ∨ f x ∈ second := by
    decide +kernel
  intro x hx
  rcases h x (mem_filter.mp hx).1 with a|b|c
  · exact a
  · exact (excluded SS J12.sub ssCard (fun j hj => even_columns _ (by omega)) b hx).elim
  · exact (excluded second checks.1 checks.2 orthogonal c hx).elim

def pick (m : ℕ) := ((pickCols m).map Prod.fst).toFinset

def test (z : ℕ × ℕ × Bool) : Bool :=
  let q := f z.1
  let key := 2 ^ QQlist.idxOf q
  decide (z.1 < 171) && QQlist.contains q &&
  ((pickCols z.2.1).all fun a => decide (a.1 < 169)) &&
  (xorCols (pickCols z.2.1) == if z.2.2 then key ^^^ (2 ^ QQlist.length - 1) else key)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem generated : lifts.map Prod.fst = singles ∧ lifts.all test = true := by decide +kernel

theorem mem_pick (m q : ℕ) (hq : q ∈ QQ) :
    q ∈ J12.C (pick m) ↔ (xorCols (pickCols m)).testBit (QQlist.idxOf q) = true := by
  have hs : List.Sublist ((pickCols m).map Prod.fst) (List.range 170) := by
    rw [← cols_keys]
    exact List.Sublist.map _ (List.filter_sublist)
  rw [J12.C,mem_filter,and_iff_right hq,odd_cols (pickCols m) (show pickCols m ⊆ cols from List.filter_sublist.subset) q hq]
  exact (congrArg Odd (List.sum_toFinset (bit q) (hs.nodup List.nodup_range))).to_iff

theorem single_eq : Z = singles.toFinset := by
  refine Subset.antisymm included ?_
  intro x hx
  have hx' := List.mem_toFinset.mp hx
  rw [← generated.1] at hx'
  obtain ⟨⟨a,m,b⟩,hm,ha⟩ := List.mem_map.mp hx'
  change a = x at ha
  subst a
  have ht := List.all_eq_true.mp generated.2 _ hm
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    List.all_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨xd,hr⟩,hs⟩,he⟩ := ht
  have hxD : x ∈ D := mem_range.mpr xd
  refine mem_filter.mpr ⟨hxD, singleton_subset_iff.mpr hxD,singleton_nonempty _,
    by rw [card_singleton];decide,pick m,mem_powerset.mpr ?_,?_⟩
  · intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact mem_range.mpr (hs z hz)
  rw [image_singleton]
  have hq : f x ∈ QQ := by rw [qq_eq,List.mem_toFinset];exact hr
  have bitspec (q : ℕ) (hq' : q ∈ QQ) :
      (2 ^ QQlist.idxOf (f x) : ℕ).testBit (QQlist.idxOf q) = true ↔ q = f x := by
    have hqm : q ∈ QQlist := by rw [← List.mem_toFinset, ← qq_eq]; exact hq'
    rw [Nat.testBit_two_pow, decide_eq_true_eq, List.idxOf_inj hr, eq_comm]
  cases b
  · left
    ext q
    by_cases h : q ∈ QQ
    · rw [mem_pick m q h, he]
      exact (bitspec q h).trans mem_singleton.symm
    · exact iff_of_false (fun ht => h (mem_filter.mp ht).1)
        (fun ht => h ((mem_singleton.mp ht).symm ▸ hq))
  · right
    ext q
    by_cases h : q ∈ QQ
    · have le := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (qq_eq ▸ h))
      simp only [mem_pick m q h, he, ite_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
        decide_eq_true le, xor_true_iff, bitspec q h, mem_sdiff, mem_singleton, h]
      simp
    · exact iff_of_false (fun ht => h (mem_filter.mp ht).1)
        (fun ht => h (mem_sdiff.mp ht).1)

end SingletonCuts

namespace ProjectionRows
open Finset PrefixRank
open Extra (R score Half)
open JRSeven (D)
open SingletonCuts (Z singles)
open scoped Classical

/-- A checked rational linear combination of the first 175 observations.
The numerator digits are biased binary integers. -/
structure Probe where
  x : ℕ
  scale : ℤ
  width : ℕ
  digits : ℕ
  total : ℤ

def Probe.val (r : Probe) (i : ℕ) : ℤ :=
  if i < 175 then (((r.digits >>> (r.width*i)) % 2^r.width : ℕ) : ℤ) -
    (2:ℤ)^(r.width-1) else 0

def probes : List Probe := [
  ⟨4,496639,23,0x1000002000004000008000011a7cd28210ab0506672d035063d960b04d56ee8579055ce0ad024558a3a5abf59966f48e68a866494b13778b1ce130530dcd9c19c44fc954dc51aa4ddcfa69b1349b7d87c30b96bdd2e67b339e89d2d2d1e8a6f0d411b3437274d0ff0ea7de2011cd494b371554ec36b624d75ebdaa43577a512ed36e67205cc676f853eb10f9e55ec3e11a87249bb4f135b8ee274b2b0d0e094e781394911b7549afc01c8ea0790daf56a06c2ade0aa6c121124aaf5fbffa4b466d859dfeb0aeb23793d2e570b70d5c70d8e56a77a3cc33719228f715872de386c9d682f9b9bad3341cdcfa53b661819b5db713f3f604cdf43857c858c8d26999ecad581cd3786f10e3567f86128cecec5777eb8d69fad7164b65c364df70e63148fc32ede9a53b0cb927bcef4591def3041cd5bfa0f73d24d409da5312de47da3481f0dfb799937aa8a9ab8eed6306d796b381325157d65167b3caeee28635467aa36e4f02e23e8227a69a84b397a27eb3c64828e127bd20faa339af3fbda58bee99de7a1a46e75428696855503fbc0699c6a0c690f5d555b485a8e8dae0b146146a4a01a8eaa38bb5d4c5161d8cda5ad65ae856b311074cdaf39542fd4499346ea68f7941794354f4559ec5acfea75fdbf261e4075131e4c0204e0e60d410f1568b578e781fa27ce13a13746f428adebe7cf0de4cd8e7e,-1644303⟩,
  ⟨8,993278,23,0x100000200000400000800000efd1a5ee365b1ea3c85492cfd4fd21d0bab8f93e6d08cadd078da7f13c7fe009f3804c8187d7f26cc099c97938d6e2a549dc2ab4b4d58716366c724c5e6687bd9a267faecacfff1dae1f84344fd796c24f4c7f9bf064b32c6a76330edd4fbd96ece3c9f787f2022d860a19fa3d47fdf59e2798bf86ad9988cc232ef728335000421c0d65c09be474fac2c8492215505c4ef7f75dd76ca96d5dfe184597818a6a79097561f797732317a8257d8cdc451ae7fc3340446eed22f945d19c5e1cd9db68eb192fdf68959de941ed7f7f7a32e02069f8891c6e25270ea24e6831e06c483d563768c00ef0e97602cf24303137ba2fd183209f79dfbffee27b8bdeae9da9b49183298d17c63a911b58df76ac3bad577bf0c2fb36b540310bae86a66a853130279b06e145216d65e856ba4a65e7d63c0647660686cef403e2014342706187af8aec3a762ef02314f1381d5e8d6cb01f6b59be4b4f7c36a0c739919c573c888eb850be6d7b5198519448b75e5796eeb2a4be4ec4bc4b4a16b3668dfa5ddb6da3b56ca06e3dfef0ec0a1c7ebb94eb57689aef4e3a5ed2bf443b1dac2d87884542fb5e9da5684b3282b83f6aefe48e4d9a179d8edd86482b47763d42889c44c0d6ca5a2c83a3516b75c235b1843386b5a7cdc75afb9fb5d74349abedce5747a0acefa957c452f32895ef588,10203604⟩,
  ⟨10,22,6,0x2082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082096596596596596596596596596597b965965965965,52⟩,
  ⟨13,22,6,0x208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820965965965965965965965965965ee5965965965965,52⟩,
  ⟨15,22,6,0x2082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082096596596596596596596596597b965965965965965,52⟩,
  ⟨17,22,6,0x208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820965965965965965965965965ee5965965965965965,52⟩,
  ⟨21,22,6,0x2082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082096596596596596596596597b965965965965965965,52⟩,
  ⟨23,22,6,0x208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820965965965965965965965ee5965965965965965965,52⟩,
  ⟨25,22,6,0x2082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082096596596596596596597b965965965965965965965,52⟩,
  ⟨28,22,6,0x208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820820965965965965965965ee5965965965965965965965,52⟩,
  ⟨30,22,6,0x2082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082096596596596596597b965965965965965965965965,52⟩,
  ⟨31,22,6,0x208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820820820965965965965965ee5965965965965965965965965,52⟩,
  ⟨32,22,6,0x2082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082096596596596597b965965965965965965965965965,52⟩,
  ⟨42,22,6,0x2082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082096596596597b965965965965965965965965965965,52⟩,
  ⟨44,22,6,0x208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820820820820820965965965ee5965965965965965965965965965965,52⟩,
  ⟨49,22,6,0x208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820820820820820820965965ee5965965965965965965965965965965965,52⟩,
  ⟨57,22,6,0x208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820820820820820820820965ee5965965965965965965965965965965965965,52⟩,
  ⟨58,22,6,0x2082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082080a82082082082082082082082082082082082082097b965965965965965965965965965965965965965,52⟩,
  ⟨59,22,6,0x208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a08208208208208208208208208208208208208202a0820820820820820820820820820820820820820ee5965965965965965965965965965965965965965,52⟩,
  ⟨71,11,5,0x4210842108421084210843708421084210842108421084210842108437084210842108421084210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421b84210739ce739ce7386e739ce739ce739ce739ce,-1⟩,
  ⟨86,993278,24,0x80000080000080000080000072c1985f7bd69f5f348d2fcc7ce1367d3ecc5222f686faa48fa9806ea9d88b4a82a669925b8cbc5e66dc69d91274e32067d67a8c98fac776086ab23c72ad928c165a9d96ca82783e7a34a28b4662998c3062d2d470baca3cafba99791c8b2f0278ac1277fb8e56d69a8eaab29e4a506ca28684ab7aa885b068964a6637ea6731227ac1507830d684f07ccaf1b8644b1065238a762d369e5e406b1880635b78922adaa07fc8715f8879285657e4f6a43eac93edf06daa868100186973267a6202a7a8a8721b0ca351ea8f2a3a7938d656217267991e6dd70a753c6a871e4ec52fa2646454665f1a8c16b2933cfe64a24a7606067ecc8478f5087a73746cb3324d4aa0c6591090ef1e54c03e7b5cc662751281472ab02948a6d26a7936428f19d05b81e8448598589e6a6d843285d3728433f0c654825f08c46d95fc896b3ca437065cb7e279024499b216aeacaa71129e7c9436531fb4b5d5069ae98661a88a75e72c730aba91b0fe8ee0c076165aaf698e85d81661cdc05c7b6285be0c5cc65260212e9d045ad358bc5b918c5ebcb65eaac08087f46639609cb7868aaa946f4ae47251f675cf5e56d7faae2aba74fa899e254f9d79c7a5e5017b452d7875f794e2097ab5d5677befad68a1b0520d9611d3a6c40398bb238140953ce84faf7e79a0a0377d18297e923397fae58cef6176bcd98c8975916dd391511fc478cb659361,5546056⟩,
  ⟨90,11,5,0x4210842108421084210842108437084210842108421084210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421084210842108421086f70842108421084210739ce739ce739ce7386e739ce739ce739ce,-1⟩,
  ⟨92,11,5,0x421084210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b842108421084210842108421b842108421b8421084210739ce739ce739ce739ce739c3739ce739ce,-1⟩,
  ⟨95,11,5,0x4210842108421084210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421084210842108421084370842108421084210842108437084210843708421084210739ce739ce739ce739ce7386e739ce739ce,-1⟩,
  ⟨96,11,5,0x4210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e108421084210842108421086e108421086e108421084210739ce739ce739ce739ce70dce739ce739ce,-1⟩,
  ⟨98,11,5,0x42108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc21084210842108421084210dc21084210dc2108421084210739ce739ce739ce739ce1b9ce739ce739ce,-1⟩,
  ⟨101,11,5,0x4210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b842108421084210842108421b842108421b842108421084210739ce739ce739ce739c3739ce739ce739ce,-1⟩,
  ⟨103,11,5,0x421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc2108437084210842108421084210842101b9ce739ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨104,11,5,0x421084210842108437084210842108421084210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421084210842108421086f708421084210842108421084210739ce7386e739ce739ce739ce739ce739ce,-1⟩,
  ⟨110,11,5,0x4210842108437084210842108421084210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421084210842108421086f708421084210842108421084210842107386e739ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨111,11,5,0x42108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e10842108421084210842108421084210dee1084210842108421084210842108421070dce739ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨113,993278,23,0x100000200000400000800001102e5e11c9ace15c47ab6d502b031e2f45c706c292f73722f876580ecb8020060c7fd37e78680d93bf663786c72b1d5aba23d5534b2a88e9c9b38db3e19978c265da8051373000e651e083cbb038693dd0b380a40f9bccd39689ccf322b0466913243608880dfdf279f62605c338020b61d86940795666773bdcd118d7cccfffbe23f29abf641c8b053f37b6e1eaafabb10818a228b35692e201e83a687f759588f68aa2086894dce867da829323bb2518044cbfbc9112df06ba3263a1eb2624a714e6f02097aa62173e12818085cf1fdf9a0776eb91dae8f15dd197ce5f93b842a9c9973ff30f168dfd30e3cfced845d04e7cdfa08620c0011e84742351625a4b6e84d672f839c58ee4a76089544452a9840f3f04c94ebfcefc517969957aeecfd8a4f91f3ade939a17ab45b59e1829cbf9b8a9f979510bfc5dfebd3d8f9f78507713c58e4a4fd4eb0ed7e2a19293502094a6c1b4b183c96138c67263a8cb777157af41b284aea7ae6c3748a2a869134d5b45b13b4bb4b5f94c999205a264925cca936091c2030f13f9e3814c6b14b8976530b1c5e12d413bc4e35533347a7c350a2452659d94e38907ecac9073a0b3164663d1de7c794cbe0cb2c87d43d14ae961bd53d48baf44e83f2b0a7e8df14fdb2243aae47655e8e8cdd46a60a968bd547112aafd25125a5a1bad5,-7946154⟩,
  ⟨123,993278,24,0x80000080000080000080000072c1985f7bd69f5f348d2fcc7ce1367d3ecc5222f686faa48fa9806ea9d88b4a82a669925b8cbc5e66dc69d91274e32067d67a8c98fac776086ab23c72ad928c165a9d96ca82783e7a34a28b4662998c3062d2d470baca3cafba99791c8b2f0278ac1277fb8e56d69a8eaab29e4a506ca28684ab7aa885b068964a6637ea6731227ac1507830d684f07ccaf1b8644b1065238a762d369e5e406b1880635b78922adaa07fc8715f8879285657e4f6a43eac93edf06daa868100186973267a6202a7a8a8721b0ca351ea8f2a3a7938d656217267991e6dd70a753c6a871e4ec52fa2646454665f1a8c16b2933cfe64a24a7606067ecc8478f5087a73746cb3324d4aa0c6591090ef1e54c03e7b5cc662751281472ab02948a6d26a7936428f19d05b81e8448598589e6a6d843285d3728433f0c654825f08c46d95fc896b3ca437065cb7e2882a4299b216aeacaa71129e7c9436531fb4b5d5069ae98661a88a75e72c730aba91b0fe8ee0c076165aaf698e85d81661cdc05c7b6285be0c5cc65260212e9d045ac430be5b918c5ebcb65eaac08087f46639609cb7868aaa946f4ae47251f675cf5e56d7faae2aba74fa899e254f9d79c7a5e5017b452d7875f794e2097ab5d5677befad68a1b0520d9611d3a6c40398bb238140953ce84faf7e79a0a0377d18297e923397fae58cef6176bcd98c8975916dd391511fc478cb659361,5546056⟩,
  ⟨124,11,5,0x42108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210dc2108421086e1084210842108421084210842108421070dce739ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨126,11,5,0x421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc2108421084210842108421b8421084210dc2108421084210842108421084210842101b9ce739ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨127,11,5,0x4210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421084210842108421084370842108421084370842108421084210843708421084210842108421084210739ce7386e739ce739ce739ce739ce739ce,-1⟩,
  ⟨129,11,5,0x42108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc2108421084210dc210842108421084210dc2108421084210842108421084210739ce1b9ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨133,11,5,0x42108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108421084210842108421084370842108421084370842108421084210843708421084210842108421084210842107386e739ce739ce739ce739ce739ce739ce,-1⟩,
  ⟨136,11,5,0x421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b84210dc210842108421084210842108421b8421084210842108421084210739ce739c3739ce739ce739ce739ce739ce,-1⟩,
  ⟨137,11,5,0x42108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421b86e1084210842108421084210842108421086e10842108421084210739ce739ce739ce70dce739ce739ce739ce,-1⟩,
  ⟨138,11,5,0x421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084370dc210842108421084210842108421084210dc210842108421084210739ce739ce739ce1b9ce739ce739ce739ce,-1⟩,
  ⟨139,11,5,0x42108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b84210842108421084210842108421086e1b8421084210842108421084210842108421b84210842108421084210739ce739ce739c3739ce739ce739ce739ce,-1⟩,
  ⟨147,11,5,0x421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421b86e1084210842108421084210842108421086e1084210842108421084210739ce739ce70dce739ce739ce739ce739ce,-1⟩,
  ⟨149,11,5,0x4210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084370842108421b8421084210842108421084210842108421b842108421084210739ce739ce739ce739c3739ce739ce739ce,-1⟩,
  ⟨152,11,5,0x421084210842108421084210842108421b8421084210842108421084210842108421b8421084210842108421084210842108421b84210842108421b8421084210842108421b8421084210842108421084210842108421b8421084210739ce739ce739ce739ce739c3739ce739ce,-1⟩,
  ⟨154,11,5,0x4210842108421084210842108421084370842108421084210842108421084210843708421084210842108421084210842108437084210842108437084210842108421084370842108421084210842108421084210843708421084210739ce739ce739ce739ce7386e739ce739ce,-1⟩,
  ⟨155,11,5,0x4210842108421084210842108421086e1084210842108421084210842108421086e1084210842108421084210842108421086e10842108421086e1084210842108421086e1084210842108421084210842108421086e108421084210739ce739ce739ce739ce70dce739ce739ce,-1⟩,
  ⟨158,11,5,0x42108421084210842108421084210dc210842108421084210842108421084210dc210842108421084210842108421084210dc2108421084210dc210842108421084210dc210842108421084210842108421084210dc2108421084210739ce739ce739ce739ce1b9ce739ce739ce,-1⟩]

def Probe.weight (r : Probe) (y : ℕ) :=
  r.total - 2 * ∑ i ∈ Extra.points y, r.val i

def Probe.valid (r : Probe) := r.scale ≠ 0 ∧
  (∑ i ∈ Extra.I, r.val i) = r.total ∧
  ∀ y ∈ D, r.weight y = if y = r.x then -r.scale else r.scale

instance (r : Probe) : Decidable r.valid := by unfold Probe.valid; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 28000000 in
theorem correct : probes.map Probe.x = singles ∧ ∀ r ∈ probes, r.valid := by decide +kernel

noncomputable def eye (x : ℕ) (d : ℕ → ℝ) := (∑ y ∈ D, d y) - 2*d x

theorem eval_probe {r : Probe} (hr : r ∈ probes) (d : ℕ → ℝ) :
    ∑ i ∈ range N, (r.val i : ℝ)*score d i = (r.scale : ℝ)*eye r.x d := by
  obtain ⟨_,tot,valid⟩ := correct.2 _ hr
  have hx : r.x ∈ D := by
    have hs : r.x ∈ singles := correct.1 ▸ List.mem_map.mpr ⟨r,hr,rfl⟩
    exact (by decide +kernel : ∀ i ∈ singles, i ∈ D) _ hs
  have h (i : ℕ) : (r.val i : ℝ)*score d i =
      ∑ y ∈ D, ((r.val i : ℝ) - 2 * if Extra.hit y i then (r.val i : ℝ) else 0)*d y := by
    simp only [Extra.score,Extra.R,sum_filter,sub_mul,mul_sub,ite_mul,zero_mul,sum_sub_distrib,
      mul_assoc,← mul_sum]
    rw [mul_left_comm (r.val i : ℝ) 2]
    simp only [mul_sum,mul_ite,mul_zero]
  have e : (∑ i ∈ range N, (r.val i : ℝ)*score d i) =
      ∑ i ∈ Extra.I, (r.val i : ℝ)*score d i := by
    change _ = ∑ i ∈ range (175+1), (r.val i : ℝ)*score d i
    rw [sum_range_succ, show r.val 175 = 0 from rfl, Int.cast_zero, zero_mul, add_zero]
    rfl
  rw [e]
  simp_rw [h]
  rw [sum_comm]
  calc
    _ = ∑ y ∈ D, ((r.scale : ℝ)*d y - if y = r.x then (r.scale : ℝ)*(2*d y) else 0) := by
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
      have eq := valid y hy
      unfold Probe.weight at eq
      rw [← tot, ← Extra.point_eq hy,Extra.traceCol] at eq
      have colEq : (∑ i ∈ Extra.I,(r.val i : ℝ)) -
          2 * (∑ i ∈ Extra.I.filter (fun i => Extra.hit y i),(r.val i : ℝ)) =
          ((if y = r.x then -r.scale else r.scale : ℤ) : ℝ) := by exact_mod_cast eq
      rw [colEq]
      split <;> push_cast <;> ring
    _ = _ := by rw [sum_sub_distrib,sum_ite_eq' _ r.x,ite_eq_left hx,← mul_sum,eye,mul_sub]


/-- Two columns at a time, pair a relation with the exterior product of the
other three columns. This is the cofactor form of Cramer's rule. -/
def volume (u v w t : Fin 4 → ℤ) := cross (ext2 u v) (ext2 w t)

set_option maxHeartbeats 2000000 in
theorem pair_ratio (u v w t a : Fin 4 → ℤ) (b c d e f : ℝ)
    (h : ∀ p, (u p : ℝ)*b + (v p : ℝ)*c + (w p : ℝ)*d +
       (t p : ℝ)*e + (a p : ℝ)*f = 0) :
    (volume u w t a : ℝ)*b + (volume v w t a : ℝ)*c = 0 := by
  have coe (i j k : Fin 4) : (co w t a i j k : ℝ) =
      (w i:ℝ)*(t j*a k-t k*a j) - w j*(t i*a k-t k*a i) + w k*(t i*a j-t j*a i) := by
    simp only [co,ext2,minor2]
    push_cast
    ring
  unfold volume cross ext2 minor2
  push_cast
  linear_combination (norm := (simp only [coe]; ring))
    (co w t a 1 2 3:ℝ)*h 0 - (co w t a 0 2 3:ℝ)*h 1 +
    (co w t a 0 1 3:ℝ)*h 2 - (co w t a 0 1 2:ℝ)*h 3

theorem ratios (i j k l t : ℕ) (a b c d e : ℝ)
    (h : ∀ p, (component p i : ℝ)*a + (component p j : ℝ)*b +
        (component p k : ℝ)*c + (component p l : ℝ)*d + (component p t : ℝ)*e = 0) :
    (det j k l t : ℝ)*b = -(det i k l t : ℝ)*a ∧
    (det j k l t : ℝ)*c = (det i j l t : ℝ)*a ∧
    (det j k l t : ℝ)*d = -(det i j k t : ℝ)*a ∧
    (det j k l t : ℝ)*e = (det i j k l : ℝ)*a := by
  have p₁ := pair_ratio (col i) (col j) (col k) (col l) (col t) a b c d e h
  have p₂ := pair_ratio (col i) (col k) (col j) (col l) (col t) a c b d e fun p => by
    unfold col
    rw [add_right_comm _ ((component p k:ℝ)*c) _]
    exact h p
  have p₃ := pair_ratio (col i) (col l) (col j) (col k) (col t) a d b c e fun p => by
    unfold col
    rw [add_right_comm _ ((component p l:ℝ)*d) _, add_right_comm _ ((component p l:ℝ)*d) _]
    exact h p
  have p₄ := pair_ratio (col i) (col t) (col j) (col k) (col l) a e b c d fun p => by
    unfold col
    rw [add_right_comm _ ((component p t:ℝ)*e) _, add_right_comm _ ((component p t:ℝ)*e) _, add_right_comm _ ((component p t:ℝ)*e) _]
    exact h p
  have h₂ : volume (col k) (col j) (col l) (col t) = -det j k l t := by
    unfold volume det cross ext2 minor2; ring
  have h₃ : volume (col l) (col j) (col k) (col t) = det j k l t := by
    unfold volume det cross ext2 minor2; ring
  have h₄ : volume (col t) (col j) (col k) (col l) = -det j k l t := by
    unfold volume det cross ext2 minor2; ring
  rw [h₂, Int.cast_neg] at p₂
  rw [h₃] at p₃
  rw [h₄, Int.cast_neg] at p₄
  change (det i k l t : ℝ)*a + (det j k l t : ℝ)*b = 0 at p₁
  change (det i j l t : ℝ)*a + -(det j k l t : ℝ)*c = 0 at p₂
  change (det i j k t : ℝ)*a + (det j k l t : ℝ)*d = 0 at p₃
  change (det i j k l : ℝ)*a + -(det j k l t : ℝ)*e = 0 at p₄
  exact ⟨by linarith only [p₁],by linarith only [p₂],by linarith only [p₃],by linarith only [p₄]⟩


structure Window (i j k l : ℕ) : Prop extends Four i j k l where
  i85 : i ≠ 85
  j85 : j ≠ 85
  k85 : k ≠ 85
  l85 : l ≠ 85

variable {i j k l : ℕ} {d : ℕ → ℝ}
theorem sparse (w : Window i j k l) (hs : supp d ⊆ {i,j,k,l,85}) (f : ℕ → ℤ) :
    ∑ u ∈ range N, (f u : ℝ) * score d u =
      (f i : ℝ)*score d i + (f j : ℝ)*score d j +
      (f k : ℝ)*score d k + (f l : ℝ)*score d l + (f 85 : ℝ)*score d 85 := by
  have sub : ({i,j,k,l,85} : Finset ℕ) ⊆ range N := by
    simp [insert_subset_iff,w.hi,w.hj,w.hk,w.hl,show 85 < N from by decide]
  rw [← sum_subset sub (f := fun u => (f u : ℝ)*score d u) (by
    intro u hu n
    exact mul_eq_zero_of_right _ (by_contra fun e => n (hs (mem_filter.mpr ⟨hu,e⟩))))]
  simp [w.ij,w.ki.symm,w.kj.symm,w.li.symm,w.lj.symm,w.kl,w.i85,w.j85,w.k85,w.l85,add_assoc]

/-- The signed singleton response on a five-position support, up to a common nonzero factor. -/
def response (i j k l : ℕ) (r : Probe) :=
  r.val i * det j k l 85 - r.val j * det i k l 85 + r.val k * det i j l 85 -
  r.val l * det i j k 85 + r.val 85 * det i j k l

set_option maxHeartbeats 1600000 in
theorem eye_response (w : Window i j k l) (hs : supp d ⊆ {i,j,k,l,85})
    (nonzero : score d i ≠ 0) (rank : det j k l 85 ≠ 0)
    {r : Probe} (hr : r ∈ probes) :
    eye r.x d ≠ 0 ↔ response i j k l r ≠ 0 := by
  have dr (p : Fin 4) := (sparse w hs (component p)).symm.trans (col_rel d p)
  obtain ⟨b,c,t,e⟩ := ratios i j k l 85 _ _ _ _ _ dr
  have hr' : (r.scale : ℝ) ≠ 0 := by exact_mod_cast (correct.2 r hr).1
  have hq : (det j k l 85 : ℝ) ≠ 0 := by exact_mod_cast rank
  have id : (det j k l 85 : ℝ) * ((r.scale : ℝ) * eye r.x d) =
      (response i j k l r : ℝ) * score d i := by
    rw [← eval_probe hr, sparse w hs]
    unfold response
    push_cast
    linear_combination (r.val j:ℝ)*b + (r.val k:ℝ)*c + (r.val l:ℝ)*t + (r.val 85:ℝ)*e
  have hn := congrArg (fun y : ℝ => y ≠ 0) id
  simpa [hq,hr',nonzero] using hn.to_iff

def six : Finset ℕ := {4,13,86,95,123,154}
def nine : Finset ℕ := {10,13,15,92,95,96,152,154,155}

def predicted (i j k l : ℕ) : Finset ℕ :=
  if i = 60 ∧ j = 121 ∧ k = 143 ∧ l = 0 then six else
  if i = 28 ∧ j = 37 ∧ k = 92 ∧ l = 94 then nine else singles.toFinset

def cert (i j k l : ℕ) : Bool :=
  decide (det j k l 85 ≠ 0) && probes.all fun r =>
    decide (response i j k l r ≠ 0) == decide (r.x ∈ predicted i j k l)

theorem predict (w : Window i j k l) (hs : supp d ⊆ {i,j,k,l,85})
    (nonzero : score d i ≠ 0) (hc : cert i j k l = true) :
    Z.filter (fun x => eye x d ≠ 0) = predicted i j k l := by
  rw [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have cov : predicted i j k l ⊆ singles.toFinset := by
    unfold predicted
    split_ifs <;> first | exact Subset.rfl | decide +kernel
  ext x
  rw [mem_filter,SingletonCuts.single_eq]
  by_cases hx : x ∈ singles.toFinset
  · rw [and_iff_right hx]
    have hm := List.mem_toFinset.mp hx
    rw [← correct.1] at hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    rw [eye_response w hs nonzero hc.1 hr]
    have hh := beq_iff_eq.mp (hc.2 r hr)
    exact ⟨fun h => of_decide_eq_true (hh.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (hh.trans (decide_eq_true h))⟩
  exact iff_of_false (fun h => hx h.1) (fun h => hx (cov h))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem initial_cert : cert 60 121 143 0 = true ∧ cert 28 37 92 94 = true ∧
    cert 0 1 13 29 = true := by decide +kernel


set_option maxRecDepth 8192 in
/-- An intersecting antichain of half-sets. Positivity excludes both strict
inclusions and disjointness whenever the two sets cannot cover the domain. -/
theorem half_sets {m : ℕ → ℝ} (pos : ∀ x ∈ D, 0 < m x)
    {A B : Finset ℕ} (sub : A ∪ B ⊆ D) (small : A.card + B.card < 171)
    (ha : Half m A) (hb : Half m B) :
    (A ∩ B).Nonempty ∧ (A ⊆ B → A = B) := by
  unfold Half at *
  constructor
  · by_contra h
    have dis : Disjoint A B := disjoint_left.mpr (fun _ a b => h ⟨_,mem_inter.mpr ⟨a,b⟩⟩)
    have bnd : (A ∪ B).card < D.card := (card_union_le _ _).trans_lt (by
      simpa [JRSeven.D] using small)
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card bnd
    have e := sum_lt_sum_of_subset (f := m) sub hx hn (pos x hx) (fun y hy _ => (pos y hy).le)
    rw [sum_union dis] at e
    linarith
  · intro h
    by_contra ne
    obtain ⟨x,hx,hn⟩ := exists_of_ssubset (show A ⊂ B from
      ⟨h,fun h' => ne (Subset.antisymm h h')⟩)
    have inc : B ⊆ D := subset_union_right.trans sub
    have e := sum_lt_sum_of_subset (f := m) h hx hn (pos x (inc hx)) (fun y hy _ => (pos y (inc hy)).le)
    linarith

set_option maxRecDepth 8192 in
theorem row_size {i : ℕ} (hi : i ∈ range N) : 2 ≤ (R i).card ∧ (R i).card ≤ 22 := by
  rw [← Extra.tab (show i ∈ Extra.I from
    mem_range.mpr ((mem_range.mp hi).trans (by decide : N < 176)))]
  exact (by decide +kernel : ∀ j ∈ range N, 2 ≤ (Extra.rows j).toFinset.card ∧
    (Extra.rows j).toFinset.card ≤ 22) i hi


variable {m : ℕ → ℝ}
theorem eye_mid (pos : ∀ x ∈ D, 0 < m x) (hi : i ∈ range N)
    (a : Half m (R i)) {x : ℕ} (hx : x ∈ D) : eye x m ≠ 0 := by
  intro e
  have s : Half m {x} := by
    unfold eye at e
    unfold Half
    rw [sum_singleton]
    linarith
  have ⟨lo,hi'⟩ := row_size hi
  obtain ⟨⟨z,hz⟩,h⟩ := half_sets pos (union_subset (singleton_subset_iff.mpr hx) (Extra.inside i))
    (by rw [card_singleton]; omega) s a
  obtain ⟨hx,hz⟩ := mem_inter.mp hz
  have he := h (singleton_subset_iff.mpr ((mem_singleton.mp hx) ▸ hz))
  rw [← he, card_singleton] at lo
  omega

theorem read_single {x : ℕ} (hx : x ∈ D) (w : ℕ → ℝ) :
    (∑ y ∈ D, if y ∈ ({x} : Finset ℕ) then -w y else w y) = eye x w := by
  have h (y : ℕ) : (if y ∈ ({x} : Finset ℕ) then -w y else w y) =
      w y - 2 * (if y = x then w y else 0) := by
    simp only [mem_singleton]; split <;> ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,sum_ite_eq',ite_eq_left hx]
  rfl

open SensorRange (liftZ readInt)

def measure (p : ℕ → ℤ) (i : ℕ) := (∑ x ∈ D, p x) - 2*readInt p i
def First : Finset ℕ := {60,121,143}
def Second : Finset ℕ := {28,37,92,94}

def Twin (g : Finset ℕ) (w v : ℕ → ℝ) :=
  (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
  (¬ ∀ x ∈ D, w x = v x) ∧ (∑ x ∈ D, w x) = ∑ x ∈ D, v x ∧
  (∀ i ∈ (range N).erase 85, score w i ^ 2 = score v i ^ 2) ∧
  score w 85 ^ 2 ≠ score v 85 ^ 2 ∧
  ((range N).erase 85).filter (fun i => score w i ≠ score v i) = g

def CheckPair (p q : ℕ → ℤ) (g : Finset ℕ) :=
  (∀ x ∈ D, 0 < p x ∧ 0 < q x) ∧ p 0 ≠ q 0 ∧ (∑ x ∈ D, p x) = ∑ x ∈ D, q x ∧
  (∀ i ∈ (range N).erase 85, measure p i ^ 2 = measure q i ^ 2) ∧
  measure p 85 ^ 2 ≠ measure q 85 ^ 2 ∧
  ((range N).erase 85).filter (fun i => measure p i ≠ measure q i) = g
instance (p q g) : Decidable (CheckPair p q g) := by unfold CheckPair; infer_instance

theorem realize {p q g} (h : CheckPair p q g) : ∃ w v, Twin g w v := by
  obtain ⟨hp,ne,sz,hm,nm,rfl⟩ := h
  have hh (z : ℕ → ℤ) (i) (hi : i ∈ range N) :
      score (liftZ z) i = (measure z i : ℝ) := by
    rw [← SensorRange.row_eq, SensorRange.row_lift z hi]
    simp [measure]
  refine ⟨liftZ p,liftZ q,fun x hx => Int.cast_pos.mpr (hp x hx).1,
    fun x hx => Int.cast_pos.mpr (hp x hx).2,?_,?_,?_,?_,?_⟩
  · intro he
    exact ne (Int.cast_injective (α := ℝ) (he 0 (by decide)))
  · unfold liftZ; exact_mod_cast sz
  · intro i hi
    rw [hh p _ (mem_of_mem_erase hi),hh q _ (mem_of_mem_erase hi)]
    exact_mod_cast hm i hi
  · rw [hh p _ (by decide),hh q _ (by decide)]
    exact_mod_cast nm
  · apply filter_congr
    intro i hi
    rw [hh p _ (mem_of_mem_erase hi),hh q _ (mem_of_mem_erase hi)]
    norm_cast

def decode (width code i : ℕ) : ℤ := ((code >>> (width*i)) % 2^width : ℕ)

/-- Common half-sets on rows 60, 121, 143. -/
def pairSix : (ℕ → ℤ) × (ℕ → ℤ) :=
  (decode 18 0x410006cc030102054071d01780058a0112c05510120c045f01b54058c0143404dd0163002c801b40058c01ab406ad0163003270163004540139804e6015e806be01aa406ad01630058c01630058c0166406ad0163008d30154406ad0163006ad01630058c011e8058c00f60046f010800297e507c048701964046b01ab408720163006ad01630058c01ab406ad0127802ec01ab4058c0163002f901630041a01b80058c016a4058c00b2006a9019b0058c01ab4058c00a4c06ad01d9003d800a5c029701aa4066c011ac06ad01b4405c701ab406ad01a9802b201ab4071d0163005fc01ab403b10179403d102018029700a5c05c70285806ad01630058c01630074f014cc02f6018980385011ac08db01630046b023900a89023ac058c015e8058c015b0046b011bc088501c2c083300e2c043800a4c058c01630058c01c2c058c00b40040801630000101630034e016300651016b006fe0163005cf0163006910214006f401d90058c011ac058c011ac059b015f4074002204139901ab4046b,
   decode 18 0x70802594081700c0c03fb014e0058e01b3405c701a5406b90110c058c0182c063b01630085001120058c011ac046b0163007f10163006c4018c8063201678045a011bc046b01630058c01630058c015fc046b0163002450171c046b01630046b01630058c01a78058c01d0006a901be00881e75c40691012fc06ad011ac02a601630046b01630058c011ac046b019e8082c011ac058c01630081f0163006fe010e0058c015bc058c02140046f012b0058c011ac058c02214046b00ed00740022040881011bc04ac01ab4046b0111c0551011ac046b011c80866011ac03fb01630051c011ac0767014cc074700c48088102204055100408046b01630058c0163003c9017940822013c8079301ab4023d0163006ad008d0008f008b4058c01678058c016b006ad01aa402930103402e501e3406e002214058c01630058c01034058c021200710016300b170163007ca0163004c7015b0041a01630054901630048700b20042400ed0058c01ab4058c01ab4057d0166c03d800a5c0daf011ac06ad)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem realize_six : ∃ w v, Twin First w v := by
  exact realize (p := pairSix.1) (q := pairSix.2) (by decide +kernel)

/-- Common half-sets on rows 28, 37, 92, 94. -/
def pairNine : (ℕ → ℤ) × (ℕ → ℤ) :=
  (decode 26 0x47d5d02ce94004845101483400233be0101cec0218a300fdc20026981004367804ff5e0086250031ada006a50c0391f90109f50035e54009604c03b8b000d64c803593200c6b68039f4900c6b6801bac5007312401cc490167b6c013377014d48403593200c6b68031ada00c6b68031ada02059cc03593200c6b6804ac7f009a60403593200c6b6803593200c6b68031ada00f9edc031ada00c6b6801009300cbcac03593200d64c808aa91011824c05ba1c00d64c801d14d00c6b6803593200c6b68031ada00d64c803593200d2f0c02b30700d64c8031ada00c6b6803bca500c6b6802ee0300f21cc031ada00ea41c0427d400d79500260eb00e480c03b8b000d64c8031ada00bfb0403593200f6ad4031ada00d64c803593200983ac042fd98f8bdb003593200ab79403cc3300d64c803593200ea48c02418b00d64c803e97500c6b680e8e3900d64c803de8900b50dc036acb00fb2ec03593200d64c803cc330268fb412df7400c6b68031ada00c6b6804260f0020f8c024eff0230914034f8300b720803e89100c6b6802dc8200934f4012f8d0000004031ada013ab0c12a11c006bd3c02dc8200f53240336f300d115401ab5d0071e0c026d41008729c031ada00c6b68031ada025e824031ada0083b2c036bc700c6b6804897700c6b6803967100c6b68036d830121994023ab700c6b6801cf8f008378003c0d700b5d8001e7af00be26c027d0400b7208031ada00b720804260f0083e94031ada00b720802dc8208a8bd802dc82,
   decode 26 0x1b857036720001b16300453900401f6008b9e4041d11008fab003cc33014a0580136560107480031ada01231c402a3bb008378002d76000f7684027d0400b720802dc8200c6b6802966b00c6b68047aef011a5ac04696b0025b6405023d004024c02dc8200c6b68031ada00c6b68031ada02a2aa402dc8200c6b6801893500f30cc02dc8200c6b6802dc8200c6b68031ada00937f4031ada00c6b6805352100c1a2402dc8200b720809f68b0075484007b9800b720804646700c6b6802dc8200c6b68031ada00b720802dc8200ba7c40382ad00b7208031ada00c6b6802790f00c6b680347b1009b504031ada00a32b4020de000b5d8003d4c900a8ec4027d0400b7208031ada00cdbcc02dc820096bfc031ada00b720802dc8200f53240205db8e1a7d002dc8200e1f3c02698100b720802dc8200a324403f42900b7208024c3f00c6b680a489700b720802572b00d85f402cae900923e402dc8200b720802698103ccb8c1262c400c6b68031ada00c6b68020fa5016c74403e6b50277b5c02e63100d64c8024d2300c6b6803593200fa1dc050627018d6cc031ada0052bc412a11c012199403593200983ac02fec100bc57c048a57011b8c403c8730106434031ada00c6b68031ada0249c4c031ada0109ba402c9ed00c6b6801ac3d00c6b68029f4300c6b6802c831006bd3c03fafd00c6b680466250109f500274dd00d7950044e0500cf46403b8b000d64c8031ada00d64c8020fa5010983c031ada00d64c803593209f85e8035932)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem realize_nine : ∃ w v, Twin Second w v := by
  exact realize (p := pairNine.1) (q := pairNine.2) (by decide +kernel)

theorem spectral {g w v} (ht : Twin g w v) (h : Window i j k l) (hi : i ∈ g)
    (subg : g ⊆ {i,j,k,l}) (ok : cert i j k l = true) :
    Z.filter (fun x => eye x w ^ 2 ≠ eye x v ^ 2) = predicted i j k l := by
  obtain ⟨hw,hv,ns,_,hag,_,eqg⟩ := ht
  have pos (x) (hx : x ∈ D) : 0 < (w+v) x := add_pos (hw x hx) (hv x hx)
  have c : Collision 85 (w+v) (w-v) :=
    collision (fun x hx => (hw x hx).le) (fun x hx => (hv x hx).le) ns
      (fun i hi e => hag i (mem_erase.mpr ⟨e,hi⟩))
  have moved : (supp (w-v)).erase 85 = g := by
    rw [← eqg]
    ext a
    simp only [supp,mem_erase,mem_filter]
    have diff : score (w-v) a = score w a - score v a := by
      simp only [score,Pi.sub_apply,sum_sub_distrib]
      ring
    rw [diff,sub_ne_zero,and_assoc]
  have hn : score (w-v) i ≠ 0 := (mem_filter.mp (mem_of_mem_erase
    (show i ∈ (supp (w-v)).erase 85 by rwa [moved]))).2
  have sub : supp (w-v) ⊆ {i,j,k,l,85} := by
    intro z hz
    by_cases e : z = 85
    · simp [e]
    have zmem := subg (moved ▸ mem_erase.mpr ⟨e,hz⟩)
    simp only [mem_insert,mem_singleton] at zmem ⊢
    exact zmem.imp_right (fun h => h.imp_right (fun u => u.imp_right Or.inl))
  have move : i ∈ (supp (w-v)).erase 85 :=
    mem_erase.mpr ⟨h.i85,mem_filter.mpr ⟨mem_range.mpr h.hi,hn⟩⟩
  have eq : Z.filter (fun x => eye x w ^ 2 ≠ eye x v ^ 2) =
      Z.filter (fun x => eye x (w-v) ≠ 0) := by
    apply filter_congr
    intro x hx
    have nz := eye_mid pos (mem_range.mpr h.hi) (c.half _ move) (mem_filter.mp hx).1
    have e : eye x (w-v) = eye x w - eye x v := by
      simp only [eye,Pi.sub_apply,sum_sub_distrib]
      ring
    have s : eye x (w+v) = eye x w + eye x v := by
      simp only [eye,Pi.add_apply,sum_add_distrib]
      ring
    have u : eye x w ≠ -eye x v := fun hb => nz (by rw [s,hb,neg_add_cancel])
    rw [e,sub_ne_zero]
    exact not_congr (sq_eq_sq_iff_eq_or_eq_neg.trans (or_iff_left u))
  exact eq.trans (predict h sub hn ok)

theorem spectrumA {w v} (h : Twin First w v) :
    Z.filter (fun x => eye x w ^ 2 ≠ eye x v ^ 2) = six := by
  exact spectral (i := 60) (j := 121) (k := 143) (l := 0) h
    ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩,by decide,by decide,by decide,by decide⟩
    (by decide) (by decide) initial_cert.1

theorem spectrumB {w v} (h : Twin Second w v) :
    Z.filter (fun x => eye x w ^ 2 ≠ eye x v ^ 2) = nine := by
  exact spectral (i := 28) (j := 37) (k := 92) (l := 94) h
    ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩,by decide,by decide,by decide,by decide⟩
    (by decide) (by decide) initial_cert.2.1

end ProjectionRows

namespace ColumnBans
open Finset J12 SingletonCuts
open ProjectionRows (six nine)
open scoped Classical

def Avail (j x : ℕ) := ∃ V ∈ ((range 169).erase j).powerset,
    J12.C V = {f x} ∨ J12.C V = QQ \ {f x}

def tickets : List (ℕ × ℕ × Bool) := [
  (4,0x1265234d499b59ace760d59635f4b72ab521fc8b55b,false),
  (4,0x1de0f7b17e2955ad35a41ed66bdb635b0a6d73c43a9,false),
  (10,0x12a08195251f9c30b85a2134dd5337617b531e32e24,true),
  (10,0x1d25556912ad90316a9eea74837ce310c41f917d8d6,true),
  (13,0x10cd4977d382d7f74c55fd4c1687d468e50ade062b1,false),
  (13,0x1f489d8be430dbf69e91360c48a800195a465149443,false),
  (15,0x2b0cb4f9d0546e8cbb88c67e336123757d1bc908ee,false),
  (15,0xd351fb3aab74ae9197c4727bd19c646e89d33dfe1c,false),
  (86,0x1338bf5f0da821db3f1c37759ff9786018f91650b05,true),
  (86,0x1cbd6ba33a1a2ddaedd8fc35c1d6ac11a7b5991fdf7,true),
  (92,0x76720743a7fdf88c639704bbabc3d7745512d5b279,true),
  (92,0x8e2f4880dcdd38914fdbb0be493e906fa1da21448b,true),
  (95,0x117e0ca708643b246663cd3b7c4c5af736101bf9847,false),
  (95,0x1efbd85b3fd63725b4a7067b22638e86895c94b6eb5,false),
  (96,0x2513f9c25dd6e1f86cd742a663ba5b3f19e0d8144a,true),
  (96,0xdd4eb60126f621e5409bf6a381471c24ed282ce2b8,true),
  (123,0x11514bba978f86c69078164ef451548a39a5d0eadbb,true),
  (123,0x1ed49f46a03d8ac742bcdd0eaa7e80fb86e95fa5b49,true),
  (152,0x109961f53da87b841c08c9d94977b352f13a48e3f0f,false),
  (152,0x1f1cb5090a1a7785cecc0299175867234e76c7ac9fd,false),
  (154,0x6893176704c5cbda9bcf508f0914ec519723f4f01c,false),
  (154,0x90ce58a47fe50bc7b783e48aebe9ab4a63eb0006ee,false),
  (155,0x158574baf1e1cb888915ae42e313b2d8b89752a8667,true),
  (155,0x1a00a046c653c7895bd16502bd3c66a907dbdde7095,true)]

def walls : List (ℕ × ℕ) := [
  (24,0x319d5d516e33fad6cc77773dba73fbb5f148c805877),
  (86,0x323feebc7859374748db5ba19a155c5085bfa3fc096),
  (79,0x1226f36a077fb700b44e1337a61a5c9c3cdb2d45e3c),
  (110,0x364f66f5fcb2df08175f8bb50359953d55ee5d54b9c),
  (113,0x22c1d88f0b33aeb985f55ce385b219ca808be11a435),
  (120,0x32b8e446d89212d82e765dca155ee11151606ec372d),
  (141,0x165248eb8c1a77c483656c532e9b45eca4dd2075b57),
  (159,0x54c7781400ee88e49e69b4fa8aec6883d61e35c65c)]

def good (j x : ℕ) := tickets.any fun t => t.1 == x && !t.2.1.testBit j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem valid : tickets.all test = true := by decide +kernel

theorem good_ok {j x} (h : good j x = true) : Avail j x := by
  obtain ⟨⟨a,m,b⟩,hm,ha⟩ := List.any_eq_true.mp h
  obtain ⟨eq,off⟩ := Bool.and_eq_true_iff.mp ha
  have e : a = x := beq_iff_eq.mp eq
  subst a
  have ht := List.all_eq_true.mp valid _ hm
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    List.all_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨_,hr⟩,hs⟩,he⟩ := ht
  refine ⟨pick m,mem_powerset.mpr ?_,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    refine mem_erase.mpr ⟨?_,mem_range.mpr (hs z hz)⟩
    intro e
    have hz' := (List.mem_filter.mp hz).2
    change (!m.testBit j) = true at off
    rw [e] at hz'
    simp [hz'] at off
  have hq : f x ∈ QQ := by rw [qq_eq,List.mem_toFinset];exact hr
  have bitspec (q : ℕ) (hq' : q ∈ QQ) :
      (2 ^ QQlist.idxOf (f x) : ℕ).testBit (QQlist.idxOf q) = true ↔ q = f x := by
    have hqm : q ∈ QQlist := by rw [← List.mem_toFinset, ← qq_eq]; exact hq'
    rw [Nat.testBit_two_pow, decide_eq_true_eq, List.idxOf_inj hr, eq_comm]
  cases b
  · left
    ext q
    by_cases h : q ∈ QQ
    · rw [mem_pick m q h, he]
      exact (bitspec q h).trans mem_singleton.symm
    · exact iff_of_false (fun ht => h (mem_filter.mp ht).1)
        (fun ht => h ((mem_singleton.mp ht).symm ▸ hq))
  · right
    ext q
    by_cases h : q ∈ QQ
    · have le := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (qq_eq ▸ h))
      simp only [mem_pick m q h, he, ite_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
        decide_eq_true le, xor_true_iff, bitspec q h, mem_sdiff, mem_singleton, h]
      simp
    · exact iff_of_false (fun ht => h (mem_filter.mp ht).1)
        (fun ht => h (mem_sdiff.mp ht).1)

/-- Even sets killing every available column provide exact obstructions
in either orientation of a cut. -/
def side (m : ℕ) := (QQlist.filter fun q => m.testBit (QQlist.idxOf q)).toFinset

def denied (j x : ℕ) := walls.any fun a => a.1 == j && decide (f x ∈ side a.2)

def blocks (a : ℕ × ℕ) :=
  decide ((side a.2).card % 2 = 0) && cols.all fun t =>
    decide (t.1 < 169 → t.1 ≠ a.1 →
      ((side a.2).filter fun q => t.2.testBit (QQlist.idxOf q)).card % 2 = 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem checked : walls.all blocks = true := by decide +kernel


theorem denied_ok {j x} (ne : denied j x = true) : ¬ Avail j x := by
  obtain ⟨⟨k,m⟩,hm,t⟩ := List.any_eq_true.mp ne
  obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp t
  have e : k = j := beq_iff_eq.mp eq
  subst k
  let S := side m
  have h : f x ∈ S := of_decide_eq_true yes
  have hS : S ⊆ QQ := by
    rw [qq_eq]
    exact fun _ h => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  have check := List.all_eq_true.mp checked _ hm
  obtain ⟨cd,atCols⟩ := Bool.and_eq_true_iff.mp check
  have hcard : S.card % 2 = 0 := of_decide_eq_true cd
  rintro ⟨V,hv,he⟩
  have col (i) (hi : i < 169) (neq : i ≠ j) : Even (∑ q ∈ S, bit q i) := by
    obtain ⟨⟨i',z⟩,hz,eq⟩ := List.mem_map.mp (show i ∈ cols.map Prod.fst from by
      rw [cols_keys,List.mem_range]; omega)
    change i' = i at eq
    subst i'
    rw [Nat.even_iff,parity_count]
    have ee : (S.filter fun q => Odd (bit q i)) =
        S.filter fun q => z.testBit (QQlist.idxOf q) :=
      filter_congr fun q hq => (cols_spec i z hz q (hS hq)).symm
    rw [ee]
    exact of_decide_eq_true (List.all_eq_true.mp atCols (i,z) hz) hi neq
  have hv' := mem_powerset.mp hv
  have hp : Even (∑ q ∈ S, ∑ j ∈ V, J12.bit q j) := by
    rw [sum_comm]
    refine even_sum _ fun j hj => ?_
    exact col j (mem_range.mp (mem_erase.mp (hv' hj)).2) (mem_erase.mp (hv' hj)).1
  have hr := Nat.even_iff.mp hp
  rw [parity_count] at hr
  have heq : (S.filter fun q => Odd (∑ j ∈ V, J12.bit q j)) = S ∩ J12.C V := by
    ext q
    simp only [mem_filter,mem_inter,J12.C]
    exact ⟨fun a => ⟨a.1,hS a.1,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩
  rw [heq] at hr
  rcases he with he|he
  · rw [he,inter_singleton_of_mem h,card_singleton] at hr
    exact (by decide : (1:ℕ) % 2 ≠ 0) hr
  have hc : S ∩ (J12.QQ \ {f x}) = S.erase (f x) := by
    ext q
    simp only [mem_inter,mem_sdiff,mem_singleton,mem_erase]
    exact ⟨fun a => ⟨a.2.2,a.1⟩,fun a => ⟨a.2,hS a.2,a.1⟩⟩
  rw [he,hc,card_erase_of_mem h] at hr
  have := card_pos.mpr (show S.Nonempty from ⟨_,h⟩)
  omega

def special : Finset ℕ := {24,86}
def separate : Finset ℕ := {79,110,113,120,141,159}
def common : Finset ℕ := {13,95,154}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem useTable :
    special ⊆ range 169 ∧ separate ⊆ range 169 ∧ Disjoint special separate ∧
    common = six ∩ nine ∧
    (∀ j ∈ special, ∀ x ∈ six, denied j x = true) ∧
    (∀ j ∈ separate, (∃ x ∈ six, good j x = true) ∧
      (∃ x ∈ nine, good j x = true) ∧ ∀ x ∈ common, denied j x = true) ∧
    (∀ j ∈ range 169, j ∉ special → j ∉ separate → ∃ x ∈ common, good j x = true) := by
  decide +kernel

noncomputable def restrict (T : Finset ℕ) (j : ℕ) := T.filter (Avail j)

theorem classification :
    ((range 169).filter fun j => restrict six j = ∅ ∨ restrict nine j = ∅) = special ∧
    ((range 169).filter fun j => (restrict six j).Nonempty ∧ (restrict nine j).Nonempty ∧
      Disjoint (restrict six j) (restrict nine j)) = separate := by
  classical
  obtain ⟨a,b,ds,cm,kill,sep,other⟩ := useTable
  have gone (j) (h : j ∈ special) : restrict six j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨mem,av⟩ := mem_filter.mp hx
    exact denied_ok (kill j h x mem) av
  have split (j) (h : j ∈ separate) :
      (restrict six j).Nonempty ∧ (restrict nine j).Nonempty ∧
        Disjoint (restrict six j) (restrict nine j) := by
    obtain ⟨⟨x,hx,u⟩,⟨y,hy,v⟩,no⟩ := sep j h
    refine ⟨⟨x,mem_filter.mpr ⟨hx,good_ok u⟩⟩,⟨y,mem_filter.mpr ⟨hy,good_ok v⟩⟩,
      disjoint_left.mpr ?_⟩
    intro z hz hk
    obtain ⟨s,av⟩ := mem_filter.mp hz
    exact denied_ok (no z (cm.symm ▸ mem_inter.mpr ⟨s,(mem_filter.mp hk).1⟩)) av
  have meet (j) (hj : j ∈ range 169) (hs : j ∉ special) (he : j ∉ separate) :
      ∃ x, x ∈ restrict six j ∧ x ∈ restrict nine j := by
    obtain ⟨x,hx,y⟩ := other j hj hs he
    rw [cm] at hx
    exact ⟨x,mem_filter.mpr ⟨(mem_inter.mp hx).1,good_ok y⟩,
      mem_filter.mpr ⟨(mem_inter.mp hx).2,good_ok y⟩⟩
  constructor
  · ext j
    rw [mem_filter]
    refine ⟨fun h => ?_,fun h => ⟨a h,.inl (gone j h)⟩⟩
    by_contra ns
    by_cases t : j ∈ separate
    · obtain ⟨u,v,_⟩ := split j t
      exact h.2.elim u.ne_empty v.ne_empty
    obtain ⟨x,u,v⟩ := meet j h.1 ns t
    exact h.2.elim (ne_empty_of_mem u) (ne_empty_of_mem v)
  ext j
  rw [mem_filter]
  refine ⟨fun h => ?_,fun h => ⟨b h,split j h⟩⟩
  by_contra ns
  obtain ⟨x,u,v⟩ := meet j h.1 (fun s => h.2.1.ne_empty (gone j s)) ns
  exact disjoint_left.mp h.2.2.2 u v

end ColumnBans

open Finset ProjectionRows

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.TriangleLogSaving.Nc01 : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let permute : ℕ := 3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905
let f := fun x : ℕ => (permute / 2^(15*x)) % 32768
let avail := fun (j x : ℕ) =>
  ∃ V ∈ ((Finset.range 169).erase j).powerset, cut V = {f x} ∨ cut V = Q \ {f x}
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let agree := fun (e : ℕ) (w v : ℕ → ℝ) => ∀ i ∈ I.erase e, sq D (b i) w = sq D (b i) v
let pos := fun w : ℕ → ℝ => ∀ i ∈ D, 0 < w i
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) =>
  ∑ x ∈ D, if x ∈ U then -w x else w x
let pair := fun (g : Finset ℕ) (w v : ℕ → ℝ) =>
  pos w ∧ pos v ∧ ¬ same w v ∧ (∑ i ∈ D, w i) = ∑ i ∈ D, v i ∧
  agree 85 w v ∧ sq D (b 85) w ≠ sq D (b 85) v ∧
  ((I.erase 85).filter fun i => lin (b i) w ≠ lin (b i) v) = g
let A : Finset ℕ := {60,121,143}
let B : Finset ℕ := {28,37,92,94}
let menu := fun (g : Finset ℕ) (j : ℕ) => D.filter fun x =>
  avail j x ∧ ∀ w v, pair g w v → sq D {x} w ≠ sq D {x} v
let J := Finset.range 169
(∃ w v, pair A w v) ∧ (∃ w v, pair B w v) ∧
(J.filter fun j => menu A j = ∅ ∨ menu B j = ∅) = {24,86} ∧
(J.filter fun j => (menu A j).Nonempty ∧ (menu B j).Nonempty ∧
  Disjoint (menu A j) (menu B j)) = {79,110,113,120,141,159}) := by
  classical
  intro D tape row b I rows nonres bit Q cut permute f avail sq same agree pos lin pair A B menu J
  have qEq : Q = J12.QQ := by
    ext q
    simp only [Q,rows,J12.QQ,mem_filter]
  have bitEq : bit = J12.bit := by
    funext q j
    unfold bit nonres J12.bit
    exact congrArg (fun d : Decidable (¬ ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q) =>
      @ite ℕ _ d 1 0) (Subsingleton.elim _ _)
  have cutEq : cut = J12.C := by
    funext V
    ext q
    simp only [cut,J12.C,mem_filter,qEq,bitEq]
  have avEq : avail = ColumnBans.Avail := by
    funext j x
    unfold avail ColumnBans.Avail
    rw [cutEq,qEq]
    rfl
  have linrow {i} (hi : i ∈ I) (w) : lin (b i) w = Extra.score w i := by
    have h : b i = Extra.R i := SensorRange.literal_eq hi
    rw [h]
    exact Extra.readout w i
  have rowsEq (w : ℕ → ℝ) {i} (hi : i ∈ I) :
      sq D (b i) w = Extra.score w i ^ 2 := SensorRange.squared hi w
  have twins : pair = Twin := by
    funext g w v
    have eq : ((I.erase 85).filter fun i => lin (b i) w ≠ lin (b i) v) =
        ((I.erase 85).filter fun i => Extra.score w i ≠ Extra.score v i) := by
      apply filter_congr
      intro i hi
      rw [linrow (mem_of_mem_erase hi),linrow (mem_of_mem_erase hi)]
    have ag : agree 85 w v = (∀ i ∈ I.erase 85, Extra.score w i ^ 2 = Extra.score v i ^ 2) := by
      apply propext
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      rw [rowsEq w (mem_of_mem_erase hi),rowsEq v (mem_of_mem_erase hi)]
    unfold pair
    rw [ag,eq,rowsEq w (show 85 ∈ I by decide),rowsEq v (show 85 ∈ I by decide)]
    rfl
  have spec (g T : Finset ℕ) (existsPair : ∃ w v, Twin g w v)
      (hit : ∀ {w v}, Twin g w v →
        SingletonCuts.Z.filter (fun x => eye x w ^ 2 ≠ eye x v ^ 2) = T) :
      menu g = ColumnBans.restrict T := by
    funext j
    ext x
    unfold menu ColumnBans.restrict
    rw [mem_filter,mem_filter,avEq,twins]
    constructor
    · rintro ⟨hx,hav,h⟩
      obtain ⟨w,v,hp⟩ := existsPair
      refine ⟨?_,hav⟩
      rw [← hit hp,mem_filter]
      have xz : x ∈ SingletonCuts.Z := by
        obtain ⟨V,hv,vc⟩ := hav
        refine mem_filter.mpr ⟨hx,singleton_subset_iff.mpr hx,singleton_nonempty _,
          by rw [card_singleton];decide,V,mem_powerset.mpr
            ((mem_powerset.mp hv).trans (erase_subset ..)),?_⟩
        rw [image_singleton]
        exact vc
      have he := h w v hp
      unfold sq at he
      rw [show D = JRSeven.D from rfl,read_single hx,read_single hx] at he
      exact ⟨xz,he⟩
    rintro ⟨xt,hav⟩
    obtain ⟨u,z,tt⟩ := existsPair
    have xd : x ∈ D := (mem_filter.mp (mem_filter.mp
      (show x ∈ SingletonCuts.Z.filter (fun x => eye x u ^ 2 ≠ eye x z ^ 2) by
        rw [hit tt];exact xt)).1).1
    refine ⟨xd,hav,?_⟩
    intro w v hp
    unfold sq
    rw [show D = JRSeven.D from rfl,read_single xd,read_single xd]
    rw [← hit hp] at xt
    exact (mem_filter.mp xt).2
  have a : menu A = ColumnBans.restrict six := spec First six realize_six spectrumA
  have b' : menu B = ColumnBans.restrict nine := spec Second nine realize_nine spectrumB
  rw [twins,a,b']
  exact ⟨realize_six,realize_nine,ColumnBans.classification⟩
