import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Core

/- RRaw -/

namespace F
open Finset
open scoped Classical
def tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
def byteAt (x j : ℕ) := (tape / 2^(8*(6*x+j))) % 256
def old (i : ℕ) := D.filter fun x => ∃ j ∈ Finset.range 6, byteAt x j = i+1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 160000000 in
theorem coord : (List.range 175).all (fun i => (List.range 171).all fun x =>
  ((List.range 6).any fun j => byteAt x j == i+1) == (code i).testBit x) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bounded : (List.range 171).all (fun x =>
    (List.range 6).all fun j => decide (byteAt x j ≤ 175)) = true := by decide +kernel

theorem old_eq : old = r := by
  funext i
  ext x
  simp only [old,r,mem_filter]
  refine and_congr_right fun hx => ?_
  have hX := List.mem_range.mpr (mem_range.mp hx)
  by_cases hi : i < 175
  · have h := List.all_eq_true.mp (List.all_eq_true.mp coord i (List.mem_range.mpr hi)) x hX
    rw [← beq_iff_eq.mp h]
    simp [List.any_eq_true]
  · have hl : packed < 2^(171*i) := lt_of_lt_of_le
      (show packed < 2^(171*175) by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hn : ¬ ∃ j ∈ range 6, byteAt x j = i+1 := by
      rintro ⟨j,hj,he⟩
      have le := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bounded x hX)
        j (List.mem_range.mpr (mem_range.mp hj)))
      omega
    rw [iff_false_intro hn]
    simp [code,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hl]
end F

/- RParity -/

namespace F
open Finset
open scoped Classical

theorem law_xor (a b : ℕ) (ha : ok (paint a)) (hb : ok (paint b)) :
    ok (paint (a ^^^ b)) := by
  intro w hw
  have h := ha w hw
  have k := hb w hw
  have eq : paint (a ^^^ b) ∩ w =
      ((paint a ∩ w) ∪ (paint b ∩ w)) \ ((paint a ∩ w) ∩ (paint b ∩ w)) := by
    ext x
    simp only [paint, mem_inter, mem_filter, Nat.testBit_xor, mem_sdiff, mem_union]
    cases a.testBit x <;> cases b.testBit x <;> simp
  have sub : (paint a ∩ w) ∩ (paint b ∩ w) ⊆
      (paint a ∩ w) ∪ (paint b ∩ w) := inter_subset_left.trans subset_union_left
  have hh := card_union_add_card_inter (paint a ∩ w) (paint b ∩ w)
  rw [eq, card_sdiff_of_subset sub]
  rw [Nat.even_iff] at h k ⊢
  omega

def lawKey (i : ℕ) : ℕ := if i = 176 then 2 ^ 171 - 1 else code i
def lawSum (s : List ℕ) : ℕ := s.foldr (fun i a => lawKey i ^^^ a) 0

theorem lawSum_ok (s : List ℕ) (hs : ∀ i ∈ s, i = 176 ∨ i ∈ I \ L) :
    ok (paint (lawSum s)) := by
  induction s with
  | nil =>
    intro W _
    simp [paint, lawSum]
  | cons i s ih =>
    change ok (paint (lawKey i ^^^ lawSum s))
    refine law_xor _ _ ?_ (ih fun j hj => hs j (.tail _ hj))
    intro W hW
    obtain ⟨_, he, hu⟩ := mem_filter.mp hW
    rcases hs i (.head _) with rfl|hi
    · have eq : paint (lawKey 176) = D := by
        ext x
        change x ∈ paint (2 ^ 171 - 1) ↔ _
        rw [paint, mem_filter, Nat.testBit_two_pow_sub_one]
        simp [D]
      rw [eq, inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp hW).1)]
      exact he
    · have ne : i ≠ 176 := by
        have lt : i < 175 := mem_range.mp (mem_sdiff.mp hi).1
        omega
      rw [lawKey, ite_eq_right ne]
      exact hu (r i) (mem_image_of_mem _ hi)

def lawMasks : List ℕ := [0x7f3ca1858e11aef079d144e25c322289f211d6d9ac5,0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0,0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860]

def lawWt (m : ℕ) : ℕ := ((List.range 171).filter m.testBit).length

theorem lawWt_eq (m : ℕ) : (paint m).card = lawWt m := by
  have eq : paint m = ((List.range 171).filter m.testBit).toFinset := by
    ext x
    simp [paint,D]
  rw [eq, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  rfl

theorem lawMeet (a b : ℕ) : (paint a ∩ paint b).card = lawWt (a &&& b) := by
  rw [← lawWt_eq]
  congr 1
  ext x
  simp [paint,Nat.testBit_and]
  tauto

def lawCheck (m : ℕ) := decide (lawWt m % 2 = 0) &&
  (List.range 175).all fun i => decide (i ∈ L) || decide (lawWt (code i &&& m) % 2 = 0)

set_option maxHeartbeats 8000000 in
theorem lawChecks : ∀ m ∈ lawMasks, lawCheck m = true := by decide +kernel

theorem lawSound (m : ℕ) (hm : m ∈ lawMasks) : paint m ∈ laws := by
  have ht := lawChecks m hm
  rw [lawCheck, Bool.and_eq_true] at ht
  obtain ⟨he,hs⟩ := ht
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_, ?_⟩
  · rw [lawWt_eq, Nat.even_iff]
    exact of_decide_eq_true he
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  change Even (paint (code i) ∩ paint m).card
  rw [lawMeet,Nat.even_iff]
  have ht := List.all_eq_true.mp hs i (List.mem_range.mpr (mem_range.mp hi))
  simpa [hn] using ht

def lawExpand (t : ℕ) : ℕ := t % 4 ||| ((t / 4) <<< 4)

def lawCert : ℕ := 0x5345b4beccffe3b6d085b14a74b8c511cd662de05a57409734135b007309954bf3dbc18b32984309c0bbc5a62614d16d2fb33ff8edb4216c509dae314473d98b785695d0cfddd6a377d4203c31883fd154cebec0868100afdb62812e6826b600e613229fe7b783166c30861381778b444c382a0f1386f853b8aaa15a94749fa542c3323347582721c150789c37c29dc5550ad4b3a4fd2a165d91da38c13906821b9c4b4a9c5f96b62ae10cc531d1b8c594c4a8d4100003e007c40000200940810040280800001400141002033f775a8ddf5080f2c420ff455b38fb021a0402bf6f8a14eccb68172dd866453837222d97fcb67f932086f48750a28120f9f4fca11df8f53b40abed7bf89cf89498acdb853b0cda05cb7619914e0dc88b65ff2d9fe4c820bd21d43b8af242755ed991dc56e4919247f5c68903278105a7c11b68568224d7cf1326962adb31b7538438906597decc0a28120f9f4fca11df8e43f41abed7af89ca88498acdb83410dce25a54e2ecb1b51708663d8ecdc62ca62544a08195444e503853be90abc8ca835291658d0a949a7a0c9610eccb68172e386e571837643d9dfdb67f962087f4834000000000000000002222000008800a2000000000080004700ac6cf746c17df45c4bb3d2dc9e09463cbd3c3201000000000000000100400008020140000000a0002000000caa227281c29df5c55e43541a94cb2d2854a4d3d024b06c9e1ea0d275837e13b1fb3a62346a32fc44c3a076c180004300dc5d017e32900af1559a8d80046549ffc179a800021806e2100bf19480578aacd46c00232a4ffe0bdd41dc579213aaf6cc8ee2b7248c923f2e34c819b4082d3e00007c000080000401281020080501000002800280004010040000000f87e4488001185028840040140ffbf816c2bfc1a0f3e84a01d9cb553d0dd9411eaca100bb0fea3c0d93c3d41a4eb06d42763f7748460d465f8888748ed8308917e8bdff89e4bf208016bbcce502b2088d5c58e90083410dce25a54e2fcb5b1570866298e8dc62ca62ab95c82a3438f49323c281160314942d8aa660a5266b2b2fcac151a1bba4991e1408b018a4a16c553305293359587e5608eefcdf4acc62033600f34c844cd4f591459307a02cf810000000000f8020488001184028040000140ffbf810433f775a8ddf5080f0c620ff45533afb021a0482bf6d8a00e247ce0e503cea9019aa10c3c3905f13c09fff6001a06d006b772686e5d06b12e17ef66a3e81a0548adfb0c4000000000000007c000000000000000004000000000040000000001f000000000000000000000000000000040001450241f3e9f9423bf1ea768153daf7f139f1293159b706821b9c4b4b6c5f96b62ae10cc531d1b8c594c5572990065513580fdfc1f760804d521d4d27d8dd1c285364d883b8af242755ed991dc56e491924775c68903278105a7c052ce472dbf46831727f8d8a8b0add342f090fcafc0710cfddd6a377d4203cb1083fd156ce3ec0868180afdbe2846da15a08935f3c4c9a5a236ec6dd4e90e269d65f7b3023fd13f7060a1babaaa875038495356adf186357edcd20000000000000000044440000110014404000000010000a7665b40b96ec3322941b9116cbfe5b3fc990437a43a85345b4beccffe3b6d085b14a74b8c515cd662de05a57429a2da5f667ff1db6842d8a13b5c6280e7b316f0ad2ba000000000000000802000040100a01000005000100000025cd04d6c01cc26453fcf6f062cd8610c2782ef16889870541e270df0a7715542b528e93f4a85c664668eb04e42245fa2f7fe2792fc82005aef33948ac822357163a40214ec3368172dd866457837222d97fcb67f932082f4875087665b40b971c37238c1bb21ecefedb3fcb1043fa41a03410dce25a54e2fcb5b1570866298e8dc72ca62546a08238056367ba360be7a2e25d9e96e4f04a31e5e9e190080d043738969538bb2c6d45c2198f63b3708b29895128208db42b41126be789934b156d98fba9c21c4832cbef66032a889ca070a77d2157919506a522cb1a142934f4192c080000000007c0102440008c20142200000a07fdfc0821450241f3e9f9423bf1c87e8347daf5f13951093159b70cfddd6a377d4203c31883fd154cebec0868140afdb6287715e484eabdb323b8adc923248bcb8d32066d020b4f82a3438f49323c281160114942d8aa660a5266b2b2fcac0caa227281c29df5c55e43541a94cb2d2844a4d3d024b0e0a83c4e1be14ee2aa856a59d27e95092ec8ed1c609c8364f0f50693ac1bf09d8fd9d311a35597e2261d03b60c0001f003e200001004a0488020140400000a000a0801019fbbad46efa8407962107fa2ad9c7d810d00015fb7c500000000000000f80000000002000000080000000000800003e000040000200940c1004028080000140014000202bfc1a0f3e84a01d9cb553d0fd9411eaca100bb0fea3c14eccb68172dd866451837222d97fcb67f932086f487502e7673fd46e7278d4941af88b15ae701fc94585f4d3a0364f0f50693ac1b509d8fddd211834197e2221d23b60c1b401addc9a1b97418c4b85fbd9a8fa0681522b7ec310151a1bba4991e1408b058a4a16c553305293359587e5608db42b41126be789934b446dd85ba9d21c4d3acbef6605140907cfa7e508efc7a9da057f6bdfc4e7c4a4c566dc1a086e712d2a717e5ad8ab863314c746e31653155cae40d0437389696d8bf2d6c55c6198a63a3718b298aae53208eefcdf4acc62033600f34ca44cd4f591459307a02cf85345b4beccffe3b6d085b14a74b8c519cd662de05a57409734135b007309954bf3dbc18b32984309d0bbc5a62610eccb68172e386e771837643d9dfdb67f962087f483400008601b8ba02fc652015eaab351b0008ca93ff82f3500004300dc42017e32900ae1559a8d80046549ffc17ba809734135b007309914ff3dbc18b3618430980bbc5a226000000000f800000000001000000000000000000020000ee2bc909d57b6647715b9246491bd71a240c9e04169f010040000000f87e0488001185028840040140ffbf816c1a086e712d2a717e5ad8ab843314c746e2165312a350411fe89fb83050dd5d1543a81c24a9ab56f8c31abf6e690a28120f9f4fca11df8e43f41bbed7af89ca88498acdb85345b4beccffe3b6d085b14276b8c531cf662de15a5741a086e712d2a717658da8b84331ec766e7165312a25041dc579213aaf6cc8ee2b7248c921f2e34c819b4082d3e007123e707281e77480cd50861e1c82f89e04fffb000d046da15a08935f3c4c9a58ab6cc4dd4e10e241965f7b30382a0f1386f853b8aaa15a94749fa5428332334758272052ce472dbf46831727fcd8a8b0add342f090fcafc07108e0158d9ee8d82ffe8b89767a5b93c128c797a786402046da15a08935f3c4c9a5a236ecedd4e90e269d65f7b30195444e503853be90abc8ca835291658d0b949a7a0c96151a1c7a4991e1408b038a4a16c553305293359597e560a8d0ddd24c8f0a04584c5250b62a99829499acac3f2b05706573b40b2b46364ff296a87cbe83c165c1aeafcc501228285d1321284ab4143c34a81b174a6fb03171288ce15fe0d079f42500ece5aa9e84eca08f5650805d87f51e0455113940e0befeebbb618d454f64568528d3b69710500004300dc5d017e32900af9559a8d80046549ffc179a823bbf37d2b31880cd803cd33113353d645164c1e80b3e01584b1d6c85f1993d1faf7714919e504b8536edeffae06c9e1ea0d275837e13b1fb3a62346b32fc44c3a076c187467c46c468573a779621ba6ade9021c0a02efad825b8000000000000000008888000022002881000000002000000000000000000802000040100a020000050001000000a5c241a5e02106ae43f7f6385aff9b920e64eeebd356801520c7292a7e2ce359b2f949b203f10f97ef56e33b6000021806e2100bf19480568aacd46c00232a4ffe0bdd414d2612cc24bfd157e614787cb44074562ccac87137370ceaad54a52b986ab43b66b11090c27f3088cc59391f7827d89faff5dc41cc212b025ec28558f51e4054fa3e614080200000007c3f62440008c28144200200a07fdfc0b60d93c3d41a4eb06d42763f7748460dc65f8888748ed8300007c00f88000040128142008050100000280028200400003e000040000200940010040280800001400140002022f19fd72dad8bb7089f886a33697730ed3f72423bf9e0da00d6ee4d0dcba0f625c2fdecd47d0340a915bf61880438d5e30e3e1c2ed3b4c1a514d1a24926a90a21836ae070994fb6aa52d039018bb0fcbbfb51f8cf1264eb035b001c48f9c1ca079c520335421878720be27813ffec00341122fd17bff13c97e41002d7799ca8564111ab8b1d20106821b9c4b4a9c5f96b62ae00cc531d1b8c594c5572b90578f7e88dc2ce69d7d3176766b921a7018303260ce2d0389c74d53face8d65cefb3dd81bf49dafa075cf79d03c040000000003e00812200046100a2100000503fefe041060a67ecfac136a5221b59e4926354d207e2d2242379d847fa27ee0c1437577550ea07092a6ad5be30c6afdb9a41a086e712d2db17e5ad8ab943314c746e31653155ca6400e22a0d73208cc0db57387b9d2181d4109b84c115a0d0e671fe3140780701a804aa8016b4529b0cc0a3ad793b0617a76023152108960fc2cc7672b3da4c74427120c9fc338b1a4495b191866836b3573697cfc69a297e88f260e1ddb30f66ba32cd5c65898f8764e87410b5e96af65b1c08421d16d0de24eec809dcce4aaa49572327847ed4ba4843f2eb35554c264808e816bee44e20c41a16017fba4b400000000000003e0000000001000000020000000000200cc80b5cc47fa9e10d361d9421fad050451c919d2be5b0a2b277f284b3c56791493666b0eb5f88d4e13983b74283615f820ecdad1c49946f9cac167f6c0471ec987b576039dd77637cb21a891a99ab7a84f22e7aac173bd0ce9ac187011ba2a807daed42d8804f7235bb529171da8ccd5b04f33e7bf3277228ba82eb68cc34fa7e31addb3be4294811ed7f02a34fd5b4a43b3f92d834d3549d4445901e81832abb6ef3de9d0150629d852247d6fb239910de35da6e000000000f800000000002000000000000000000020000219ebd78aaf9ccd638e8763a9e32c0d00ead80dfd8ca863bedccb02bba2d154b3fc78106400f51e6ee7a67abf4000000000000000000000000000000000000000000010000000000000000000000000000000000000000000004041eb14abeb758b578bb09090e9abc6400e91cd53a1b9014b391cb6fd1a0c5c9fc362a2c2b74d0bc243f2bf01c4000000000000000000000000000000000000000000004000000000000000000000000000000000000000000001

def lawPerm : List ℕ := (List.range 177).filter fun i => decide (i = 176 ∨ i ∈ I \ L)
def lawTag (x : ℕ) := (lawCert >>> (181 * x)) % 16
def lawAt (x : ℕ) := lawPerm.filter (lawCert >>> (181 * x + 4)).testBit

theorem lawAt_valid (x : ℕ) : ∀ i ∈ lawAt x, i = 176 ∨ i ∈ I \ L := by
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hi).1).2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem lawCertified : ∀ x ∈ List.range 171,
    lawSum (lawAt x) = 2 ^ x ^^^ lawExpand (lawTag x) := by
  decide +kernel

theorem lawExpand_xor : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16, (a ^^^ b) < 16 ∧
    lawExpand (a ^^^ b) = lawExpand a ^^^ lawExpand b := by
  decide +kernel

theorem lawExpand_sep : ∀ a ∈ List.range 16,
    (∀ m ∈ lawMasks, lawWt (lawExpand a &&& m) % 2 = 0) → a = 0 := by
  decide +kernel

theorem lawParity (W : Finset ℕ) (a b : ℕ) :
    (paint (a ^^^ b) ∩ W).card % 2 =
    ((paint a ∩ W).card + (paint b ∩ W).card) % 2 := by
  have eq : paint (a ^^^ b) ∩ W =
      ((paint a ∩ W) ∪ (paint b ∩ W)) \ ((paint a ∩ W) ∩ (paint b ∩ W)) := by
    ext x
    simp only [paint, mem_inter, mem_filter, Nat.testBit_xor, mem_sdiff, mem_union]
    cases a.testBit x <;> cases b.testBit x <;> simp
  have sub : (paint a ∩ W) ∩ (paint b ∩ W) ⊆
      (paint a ∩ W) ∪ (paint b ∩ W) := inter_subset_left.trans subset_union_left
  have hh := card_union_add_card_inter (paint a ∩ W) (paint b ∩ W)
  have hl := card_le_card sub
  rw [eq, card_sdiff_of_subset sub]
  omega

theorem lawReduce (V : Finset ℕ) (hV : V ⊆ D) :
    ∃ a < 16, ∀ W ∈ laws, (V ∩ W).card % 2 = (paint (lawExpand a) ∩ W).card % 2 := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨0, by decide, fun W _ => ?_⟩
    have he : lawExpand 0 = 0 := rfl
    simp [he, paint]
  | @insert x V hx ih =>
    have hxd := hV (mem_insert_self x V)
    obtain ⟨a,ha,hav⟩ := ih ((subset_insert x V).trans hV)
    have hb : lawTag x < 16 := Nat.mod_lt _ (by decide)
    have hu := lawCertified x (List.mem_range.mpr (mem_range.mp hxd))
    obtain ⟨hc,he⟩ := lawExpand_xor a (List.mem_range.mpr ha)
      (lawTag x) (List.mem_range.mpr hb)
    refine ⟨_,hc,fun W hW => ?_⟩
    have h := lawSum_ok _ (lawAt_valid x) W hW
    rw [hu,Nat.even_iff,lawParity] at h
    rw [he,lawParity]
    have eq : paint (2^x) = {x} := by
      ext y
      simp [paint,Nat.testBit_two_pow]
      grind
    have h' := hav W hW
    rw [eq] at h
    by_cases hxw : x ∈ W
    · have h1 : insert x V ∩ W = insert x (V ∩ W) := by
        ext y
        simp only [mem_inter,mem_insert]
        grind
      have h2 : ({x} : Finset ℕ) ∩ W = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr hxw)
      rw [h2,card_singleton] at h
      rw [h1,card_insert_of_notMem (fun hm => hx (mem_inter.mp hm).1)]
      omega
    · have h1 : insert x V ∩ W = V ∩ W := by
        ext y
        simp only [mem_inter,mem_insert]
        grind
      have h2 : ({x} : Finset ℕ) ∩ W = ∅ := by
        ext y
        simp only [mem_inter,mem_singleton,notMem_empty]
        grind
      rw [h2,card_empty] at h
      rw [h1]
      omega

theorem ok_iff_masks (V : Finset ℕ) :
    ok V ↔ ∀ m ∈ lawMasks, Even (V ∩ paint m).card := by
  refine ⟨fun hv m hm => hv _ (lawSound m hm), ?_⟩
  intro hv
  obtain ⟨a,ha,haV⟩ := lawReduce (V ∩ D) inter_subset_right
  have hh (W : Finset ℕ) (hW : W ∈ laws) :
      (V ∩ W).card % 2 = (paint (lawExpand a) ∩ W).card % 2 := by
    have h := haV W hW
    rwa [inter_assoc,inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp hW).1)] at h
  have he : a = 0 := by
    apply lawExpand_sep a (List.mem_range.mpr ha)
    intro m hm
    rw [← lawMeet,← hh _ (lawSound m hm)]
    exact Nat.even_iff.mp (hv m hm)
  intro W hW
  rw [Nat.even_iff,hh _ hW,he,show lawExpand 0 = 0 from rfl]
  simp [paint]

end F
