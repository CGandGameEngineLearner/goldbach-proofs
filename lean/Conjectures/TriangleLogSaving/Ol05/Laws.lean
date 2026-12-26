import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Base

/- ParityFive -/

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

def lawMasks : List ℕ := [0x774adcf90d56169b36ec44fe8fa847aedca58732c41,0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0,0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860]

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

def lawCert : ℕ := 0xa3c3fcb8ac94032a1631cd870c5301920165ba0ba21f474ee4ca2c07f04b4031cd6b4da203a8141e39f2bd45c628f0ff2e2b2500ca858c7363c394c06480d96e82a887d092a1192ce1100e345586320aa4139abc3b59381705aa0e9dc994580fe096886b9ad69b440e50283c73e57a838c3df42687c6b597db9e588ffa0a795406544c6c252a3d21efa1343e35acbedcf2c47fc053caa032e663212b51e91804a0baeabc2450be4b239aae58261bc7d3c003d2dc901bbfb32f449408c628112ae6fdcde489a67cb02b0c26424a8464b3844038d35418c82a984c6af0ed64e05c14a82e01b91aa5cb48784cb28dd72a8dd42a80afc91a0c9241f485dc7f1536d49c5106edae2412dcfe2141e4d9dd1b8b805046a972d21e132ca375caa3750aa02bf2478324901c56c88b5f43b0dc5168aa26776b011255326f22cfe1e04b78cc69766ca6e7ca22f0feef47470440b8e075fc6c1f485dc7f1536d49c5117e9af2412ddfe2111f4d9dd1b841a55f84aadd87b65030baa07821818a9c8714156f54c71885b7a3411c035e4556121d13fb4165fb40b258f5f42a01b91aa5c8a8705e928d913a87d52a80aac91b0c96503778a651012811cc608157cd734bd3334cd1607e30488a3baa7bdd39929263ad93dab5f7aa423a082945b1e6d400000000000000100400008020140000000a00020000038c42dbd1a08e01bb22ab590e89f9a0a6fda0592c7efa0b1921bf46484080211878e58970ab95c28f3c4f0111182a09c6f9616c20029a5b9ee8cdc530ee2c09b27050f2c1504e37cb04e10014d2dcf7466e298771604d938286960e2b6445afa1d86e28b455133bb5888922993f1167f0f0377f66510928118c502255cdfb9bc9134cf96056384c8610212559f58c25b28599ba02237f1972e0e8c1bfbee86165ffbf76f222eeab7cbbff4efbf308c50e1e20eb75c1632437e8c908102c230f1db16e1d72b851e689e822230000000000000000044000022110000000880001000000c02505d755e12285f2591cd572c130de3e9e0011691881d30d0d3ab2d745f766917b37c765787db47ea2cb422c0e986fa9d596ba2fbb348bd9be3b2bc3eda3f5164a116104f891eead368ecb4854eebb8cc12fc2506644251caf88ab3db9f54c285e70e7370742e5fd3e492fd2a681bbc424a8464b3844038d15618c82a904e6af0ed64605c16a82cee382df8951a639d00750b4b1cbd03c84bbd91483eb011630130e6969b9d1dc6972e342a120f2195acde965c0ebb5c9cacb9a47b8262aebd41c68a273bcf3a673e0504000000001f000000000000000000000000000000040003e90bb8fe2a6da938a20ddb5c4c25b9fc4283c9b3ba371804a0baeabdd450be4b239aae58261bc7d3c0022d2110e9dc994580fe09680639ad69b440750283c63e57a8b8c1c56c88b5f43b0dc5168aa26776b811255326f22cfe1e0000003e0000000000000000000000000000400008000092a1192ce1100e34d506320aa6131abc3b59b817052a012de331a5d9b29b9f28894bf9bd1d1c9102cbc1d7f1b00466c04c39a5a6e74771a5cb8d0a8482c8656b27a597006ef14ca202502398c102af9ae697a666d9a2c0fc60911700dc8d52e5a43c265146eb9546ea154057e48d064920a3c3fcb8ac94032a1631cd870c5301960165ba0ba21f451e1fe5c564a01950b18e6c7872980c101b2dd05510fa000000000000000802000040100a010000050001000001d3b9328b01fc12d10d735ad36881ca0507867caf50718905d84c546f16fcf1a9bf420089a0a7f146b7e39b42e000000000000000001100000884400800022000040000028ee55d085ee4a41c4a6e72e85f4af08e935e511cb9b51500dc8d52e45438274946c89d43ea954055648d864b28c02505d755e12285f2591cd572c130de3f9e001e96e4851dd53dee9cc94939d6c9ed5afbd5211d0414a2d8f36a106957e12ab761ed940c2ea81e086062a621c5055bd53025bc6634bb365373e511787f7783a382205c703afe360e310b6f46823806bc8aac243a27f682cbf78164b1ebe84559edcfaa6142f38739b83a172fc9f2497e95340dde23e90bb8fe2a6da938a22fd35e5825bbfc4223e9b3ba37092a1192ce1100e345586320aa4139abc3b59781705aa038ad9116be8761b8a2d1544ceed222248a64fc459fc3c5df0fdfa54b326cea55de489f90c0f0d8a4b602949fae38c42dbd1a08e01bb22ab590e89f9a0a6fca0592c7efa0f7d09a1f1ad65f6e79623fe029e5501b73319095a8f4858c90dfa3242040108c3c72c4b855cee1479e2780888c0ddfd997a24a046314089d737ee6f244d33e581586132125423259c2201c69aa0c64154c26357876b0702e0a541d76b939597348f704c55d7a818d144e779e74ce7c0a081bbfb328849408c628116ae6fdcde489a67cb02b1c2646165ffbf76f222eeab7cbbff6efbf308c50e1e20eb75c2e01b91aa5cb48784c928dd72a8dd42a80afc91a0c9241700a08d52e5a43c261946eb9546ea154057e48f06492058c90dfa3242040b08c3c76c5b875dae1479a27a0888c0458c04c39a5a6e74571a5cb8d0a8483c8656b37a59700e986fa9d596ba2fbb308bd9be3b2bc3eda3f5164a116025bc6634bb365373e511297f3723a3922059783afe360fa42ee3f8a9b6a4e288376d710096e7f10a0f26cee8dc601282ebaaf09142f92c8e68b960986f1f4f0008b48c430094175d57ba8a17c9647315cb04c378fa780045a422104f891eead368ecb4854eeb98cc12fc2506644251caf8a3c3fcb8ac94032a1631cd870c53019a0165ba0ba21f474ee4ca2c07f04b4031cd6b4da203a8141e29f2bd45c62a01b91aa5c8a8707e928d913a87d52a80aac91b0c965054138df2c2d8400534b73d519b8a61dc581364e0a1e582a09c6f9609c20029a5b9fe8cdc530ee2c09b27050d2c74ee4ca2c07f04b4435cd6b4da20728141e79f2bd41c6000000000f800000000001000000000000000000020000715b222d7d0ec37145a2a899dda8044954c9bc8b3f878610212559f58c25f28599ba02237f1972e0e8c1bfbee8601282ebaaf09142f92c8e6ab960986f1e4f000f4b724023360261cd2d373a7b8d2e5c68542416432b593d2cb81f485dc7f1536d49c5117e9af3412ddfe2111f4d9dd1b8a3c3fcb8ac94032a1631cd8f0e5301b20365ba0aa21f420d2afc2556ec3db28185d503c10c0c54a438a0ab7aa60e2b6445afa1d86e28b455133bb7888922993f1167f0f16771c16fc4a8d33ce803a85a58e5e81e425dec8a41f5812de331a5d9b29b9f288bc3fbbf1d1c1102e381d7f1b03df42687c6b597db9e588ffa0a795406144c6c252a3d20000003e0000000000004000000000000000400008000147754f7ba732524875b27b56bef54847410528b63cda812de331a5d9b29b9f28894bf9b51d1c9102cbc1d7f1b071885b7a3411c035e4556121d13fb4165fa40b258f5f40e986869d596ba2fbb368bd9be3b2bc3eda3f5165a116074c37d4eacb5d17dd9e45ecdf1d95e1f6d1fa8b2508b0820df9364045633f3870c56923e5d6713cd7ae3e8be544db736970909b1495a704ce5f14201df5580b2271eeec30b2ffdfbb79117755be5dff877df98462870f1075bae1c6216de8d04700dd9155ac8744fcd0537fd02c963f7d02a09c6f9616c20029a5b9e68cdc530ee2c09b27050f2c413e247bab4da3b2d2153bafe3304bf094199109472be069bbb9b97577b99d51cc84aa0e83bc62f33569622f0f0b1921bf46484080211878e58970ab85c28f3c4f011118b1e3b8856d188cd9ac80ca609089b8283e85d425095380dde2994404a0473182055f35cd2f4ccc334581f8c122000000000000000802000040100a02000005000100000187dd50ca488c1cac1df641597d8bf149764fd845dc6687be84d0f8d6b2fb73cb11ff014f2a80eb998c84ad47a41504e37cb04e10014d2dce7466e298771604d9382869622708e90737e08ca231a94cbf0658c5e0b5b021efcbb60d1aaf4b5daf986e911772977985c03b21126d8f401f7828588f5031fc41ed084ba36d8a2d4ad592955a49f66143081092acfac6129942ccdd0111bf8cb9707460dfdf741632437e8c908102c230f1db16e1d7ab851e689e822230377f665e8928118c502215cdfb9bc9134cf96056184c81bbfb328849408c62811aae6fdcde489a67cb02b1c264307085a0885144562565de72b1b8cf6b5537230e7e51c022c60261cd2d373a1b8d2e5c6854241e432b59bd2cb806292fbf8b53592a8299661da7f872c605689bca1cefe8d02762dd5a2c623fbc81f15701c960f2bf32620f5f8f059dc705bf12a34d73a00ea1696397a0790977b22907d60000000000000000088000044220080001100002000001804a0baeabc2450be4b239bae58261bc7d3c0022d2310480f6e771803669c1cf3d67f631206501c713228fe3d46d5aa286926ca1b75674d819cef3e5279e254034436fc22acf6e7d530a179c39cdc1d0b97d4f924bf4a9a06ef11f4aea6e2736894edd8b17fa3cda41d090e894834b18d808cd8098734b4dceaee34b971a15090590cad64f4b2e0601282ebaaf75142f92c8e7ab960986f1f4f0008b48442e014124a5c348784c320dd72a8dd42a80af891e0492c1d316490fe9e20c8f25e24858ca5bfd522912e88abe630c14b898dea490a8d1c395193047f86d721fca0515473c340cfb49621345979c617db17e7083ea170fb902947ce0e16d92bf474f273b0b4709c72815fb500e01297419cd0b246d2f45a010f2541a0e2d663a25892539824dd7b9c0c94130aa018ea3af06b966e8ca11f920006b2a17a1f7075dae4e565cd23dc131575ea1e345139de79d339f02820cc80b5cc47fa9e10d361d9421fad050451c919d2be5b056d950c0ede10f9000832f501d836547781c408470aa099a41750f3e1cbe1cce325adea9b5f932d734077259a02cdb8c192eec0179c33433844ec4da0d9939ad16ed2ee2c3deaccbb936a40132ab1fff371a80c0b3f9c801a10a0f0430c9b9a1d87fd0d938e27d7ac68b17b308cc69bac8cbe913144cfdaacb101b4e5dedd47540ad827e50a599c08369e2e501fb6b9160c90f9c7c02d2d5f889428ca40c000000000f800000000002000000000000000000020001229e09df548086917433bad08bdba2f94a9fa8c82faa0f90d07545676a71612408d147e13d7118c87c2359913400000000000000000000000000000000000000000001000000000000000000000000000000000000000000000405693b2faea429adb5857c529123003525368b0da69d10000000f80000000000020000000000000001000020000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000001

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

/- BigFive -/

namespace F
open Finset
open scoped Classical

def bigTape : ℕ := 0x8020810800000000800000000000020001000000000400000000000000000000000040000000000000000040000000200908080200021000180168014253208800a00000101480301521102c044000000f00340204606100400060400000100060000004000800002010020002800000001238a8530002aa80290040480200802e5820430a0ad098aab0883702a1809687d43f330a82045055100000000000000100018841020000000000000000000100040000000002000000000008000200000000000000100000008920000000000000000200000010000000000000000000008000000000000000000000100000000000000000000000008000000000000000010000000000000000000000080000000000000000000080a00000000000000000000000000000000000000004000000000000000000000000400000000000000000080000000000000000004000000000000000000000008000000000000000000020000000000000000000000010000000000000000000000000400000000000000001008000000000020000001000040000000000000000080000000000000000000000000000020000000000000000100000000000000000000002090
def bigBits (i : ℕ) := (bigTape >>> (171*i)) % (2^171)
def bigRow (i : ℕ) := paint (bigBits i)
def bigIdx (k : ℕ) : Finset ℕ :=
  if k = 0 then range 17 else if k = 1 then range 11 ∪ Ico 17 21 else range 11
def bigAnchor (k : ℕ) : ℕ := if k = 0 then 0x108000101000000000000080000001 else 0x74e9b4ea607049d9c553ddf2355715ca0e0ac031341
def bigPart (k i : ℕ) := if i = 21 then bigAnchor k else bigBits i
def bigRep (i : ℕ) : ℕ := ([4,2,24,25,53,59,40,132,55,48,69,12,9,38,138,6,8,3,1,65,32] : List ℕ)[i]?.getD 0
def bigFamily (k : ℕ) := (bigIdx k).powerset.image fun J => J.biUnion bigRow
def bigUnion := bigFamily 0 ∪ bigFamily 1
noncomputable def bigNet := bigUnion.filter fun V => V.Nonempty ∧ V ∉ B ∧ D \ V ∉ B

theorem bigKey : ∀ i ∈ range 21, bigRep i ∈ D ∧ (bigBits i).testBit (bigRep i) = true ∧
    ∀ j ∈ range 21, (i < 17 ∨ j < 11 ∨ 17 ≤ j) →
      (bigBits j).testBit (bigRep i) = true → i = j := by
  decide +kernel

theorem bigSmall : ∀ k ∈ range 3, ∀ i ∈ bigIdx k, i < 21 ∧
    (k = 0 → i < 17) ∧ (k ≠ 0 → i < 11 ∨ 17 ≤ i) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem bigCheck : ∀ k ∈ range 2,
    (bigAnchor k).testBit 0 = true ∧
    (∀ x ∈ List.range 171, ∃ i ∈ insert 21 (bigIdx k), (bigPart k i).testBit x = true) ∧
    (∀ i ∈ insert 21 (bigIdx k), ∀ j ∈ insert 21 (bigIdx k),
      i ≠ j → bigPart k i &&& bigPart k j = 0) := by
  decide +kernel

theorem bigPart_row {i k : ℕ} (hk : k < 2) (hi : i ∈ bigIdx k) :
    paint (bigPart k i) = bigRow i := by
  have hl := (bigSmall k (mem_range.mpr (by omega)) i hi).1
  simp [bigRow,bigPart,show i ≠ 21 by omega]

theorem bigAnchor_mem {k : ℕ} (hk : k < 2) : 0 ∈ paint (bigPart k 21) :=
  mem_filter.mpr ⟨by decide,by simpa [bigPart] using (bigCheck k (mem_range.mpr hk)).1⟩

theorem bigPart_eq {k i j x : ℕ} (hk : k < 2)
    (hi : i ∈ insert 21 (bigIdx k)) (hj : j ∈ insert 21 (bigIdx k))
    (hx : x ∈ paint (bigPart k i)) (hy : x ∈ paint (bigPart k j)) : i = j := by
  by_contra h
  have hz := (bigCheck k (mem_range.mpr hk)).2.2 i hi j hj h
  have hh : (bigPart k i &&& bigPart k j).testBit x = true := by
    rw [Nat.testBit_and,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
    rfl
  simp [hz] at hh

theorem bigFamily_iff (k : ℕ) (hk : k < 2) (V : Finset ℕ) :
    V ∈ bigFamily k ↔ V ⊆ D ∧ 0 ∉ V ∧
    ∀ i ∈ insert 21 (bigIdx k), ∀ x ∈ paint (bigPart k i), ∀ y ∈ paint (bigPart k i),
      x ∈ V → y ∈ V := by
  constructor
  · intro hv
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hv
    have hs := mem_powerset.mp hj
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).1
    · intro hn
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hn
      rw [← bigPart_row hk (hs hi)] at h
      have he := bigPart_eq hk (mem_insert_of_mem (hs hi)) (mem_insert_self _ _)
        h (bigAnchor_mem hk)
      have hl := (bigSmall k (mem_range.mpr (by omega)) i (hs hi)).1
      omega
    · intro i hi x hxi y hyi hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      rw [← bigPart_row hk (hs hj)] at hxj
      have he := bigPart_eq hk hi (mem_insert_of_mem (hs hj)) hxi hxj
      subst j
      exact mem_biUnion.mpr ⟨i,hj,by rwa [← bigPart_row hk (hs hj)]⟩
  · rintro ⟨hd,hz,hm⟩
    refine mem_image.mpr ⟨(bigIdx k).filter (fun i => bigRow i ⊆ V),
      mem_powerset.mpr (filter_subset _ _),?_⟩
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hx
    · intro x hx
      have hxD := hd hx
      obtain ⟨i,hi,hb⟩ := (bigCheck k (mem_range.mpr hk)).2.1 x
        (List.mem_range.mpr (mem_range.mp hxD))
      have hx' : x ∈ paint (bigPart k i) := mem_filter.mpr ⟨hxD,hb⟩
      have hall := hm i hi x hx'
      rcases mem_insert.mp hi with rfl|hi
      · exact False.elim (hz (hall 0 (bigAnchor_mem hk) hx))
      · rw [bigPart_row hk hi] at hx' hall
        exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,fun y hy => hall y hy hx⟩,hx'⟩

end F

/- BigCount -/

namespace F
open Finset
open scoped Classical

theorem bigMatch {k l : ℕ} {J K : Finset ℕ}
    (hk : k < 3) (hl : l < 3) (hc : k = l ∨ k = 0)
    (hj : J ⊆ bigIdx k) (ht : K ⊆ bigIdx l)
    (he : J.biUnion bigRow ⊆ K.biUnion bigRow) : J ⊆ K := by
  intro i hi
  obtain ⟨hi1,hi2,_⟩ := bigSmall k (mem_range.mpr hk) i (hj hi)
  obtain ⟨hd,hb,hr⟩ := bigKey i (mem_range.mpr hi1)
  have hm : bigRep i ∈ J.biUnion bigRow :=
    mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hd,hb⟩⟩
  obtain ⟨j,hj,hf⟩ := mem_biUnion.mp (he hm)
  obtain ⟨hj1,_,hj2⟩ := bigSmall l (mem_range.mpr hl) j (ht hj)
  have heq := hr j (mem_range.mpr hj1) (by omega) (mem_filter.mp hf).2
  rwa [heq]

theorem bigFamily_card (k : ℕ) (hk : k < 3) :
    (bigFamily k).card = 2 ^ (bigIdx k).card := by
  rw [bigFamily,← card_powerset]
  apply card_image_iff.mpr
  intro J hj K ht he
  have hJ := mem_powerset.mp hj
  have hK := mem_powerset.mp ht
  exact Subset.antisymm (bigMatch hk hk (.inl rfl) hJ hK (le_of_eq he))
    (bigMatch hk hk (.inl rfl) hK hJ (le_of_eq he.symm))

theorem bigInter : bigFamily 0 ∩ bigFamily 1 = bigFamily 2 := by
  have h : bigIdx 0 ∩ bigIdx 1 = bigIdx 2 := by decide +kernel
  ext V
  rw [mem_inter]
  constructor
  · rintro ⟨h0,h1⟩
    obtain ⟨J,hj,rfl⟩ := mem_image.mp h0
    obtain ⟨K,ht,he⟩ := mem_image.mp h1
    have hJ := mem_powerset.mp hj
    have hK := mem_powerset.mp ht
    have hs := bigMatch (by decide : 0 < 3) (by decide : 1 < 3) (.inr rfl) hJ hK
      (le_of_eq he.symm)
    have h2 : J ⊆ bigIdx 2 := by
      rw [← h]
      exact subset_inter hJ (hs.trans hK)
    exact mem_image.mpr ⟨J,mem_powerset.mpr h2,rfl⟩
  · intro hh
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hh
    have hs := mem_powerset.mp hj
    rw [← h] at hs
    exact ⟨mem_image.mpr ⟨J,mem_powerset.mpr (hs.trans inter_subset_left),rfl⟩,
      mem_image.mpr ⟨J,mem_powerset.mpr (hs.trans inter_subset_right),rfl⟩⟩

theorem bigCount_aux (P Q : Finset (Finset ℕ)) (hp : P.card = 2^17)
    (hq : Q.card = 2^15) (hi : (P ∩ Q).card = 2^11) : (P ∪ Q).card = 161792 := by
  have h := card_union_add_card_inter P Q
  rw [hp,hq,hi] at h
  omega

theorem bigUnion_card : bigUnion.card = 161792 := by
  unfold bigUnion
  refine bigCount_aux (bigFamily 0) (bigFamily 1) ?_ ?_ ?_
  · rw [bigFamily_card 0 (by decide),show (bigIdx 0).card = 17 by decide]
  · rw [bigFamily_card 1 (by decide),show (bigIdx 1).card = 15 by decide]
  · rw [bigInter,bigFamily_card 2 (by decide),show (bigIdx 2).card = 11 by decide]

theorem bigUnion_mem {V : Finset ℕ} (h : V ∈ bigUnion) : ∃ k < 2, V ∈ bigFamily k := by
  rcases mem_union.mp h with h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩

theorem bigUnion_sub {V : Finset ℕ} (h : V ∈ bigUnion) : V ⊆ D := by
  obtain ⟨k,hk,hv⟩ := bigUnion_mem h
  exact ((bigFamily_iff k hk _).mp hv).1

theorem bigUnion_zero {V : Finset ℕ} (h : V ∈ bigUnion) : 0 ∉ V := by
  obtain ⟨k,hk,hv⟩ := bigUnion_mem h
  exact ((bigFamily_iff k hk _).mp hv).2.1

set_option maxHeartbeats 3000000 in
theorem bigRowCheck : ∀ i ∈ List.range 21, ∀ m ∈ lawMasks,
    lawWt (bigBits i &&& m) % 2 = 0 := by
  decide +kernel

theorem bigUnion_ok {V : Finset ℕ} (h : V ∈ bigUnion) : ok V := by
  obtain ⟨k,hk,hv⟩ := bigUnion_mem h
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hv
  have hs := mem_powerset.mp hj
  clear h hj hv
  induction J using Finset.induction_on with
  | empty => exact fun W _ => by simp
  | @insert i J hi ih =>
    have hsi := hs (mem_insert_self i J)
    have hsJ := (subset_insert i J).trans hs
    have hl := (bigSmall k (mem_range.mpr (by omega)) i hsi).1
    have ho : ok (bigRow i) := by
      rw [ok_iff_masks]
      intro m hm
      rw [bigRow,lawMeet,Nat.even_iff]
      exact bigRowCheck i (List.mem_range.mpr hl) m hm
    rw [biUnion_insert]
    intro W hw
    have he : (bigRow i ∪ J.biUnion bigRow) ∩ W =
        (bigRow i ∩ W) ∪ (J.biUnion bigRow ∩ W) := by
      exact union_inter_distrib_right _ _ _
    have hd : Disjoint (bigRow i ∩ W) (J.biUnion bigRow ∩ W) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (mem_inter.mp hy).1
      have hxi := (mem_inter.mp hx).1
      rw [← bigPart_row hk hsi] at hxi
      rw [← bigPart_row hk (hsJ hj)] at hxj
      have e := bigPart_eq hk (mem_insert_of_mem hsi) (mem_insert_of_mem (hsJ hj)) hxi hxj
      exact hi (e.symm ▸ hj)
    rw [he,card_union_of_disjoint hd]
    exact (ho W hw).add (ih hsJ W hw)

end F

/- BigNet -/

namespace F
open Finset
open scoped Classical

def bigPass (k v : ℕ) : Bool := !(v.testBit 0) &&
  decide (∀ i ∈ insert 21 (bigIdx k),
    v &&& bigPart k i = 0 ∨ v &&& bigPart k i = bigPart k i)

theorem bigBitBound : ∀ k ∈ range 2, ∀ i ∈ insert 21 (bigIdx k), bigPart k i < 2^171 := by
  decide +kernel

theorem bigBitIn {v x : ℕ} (hv : v < 2^171) (hx : v.testBit x = true) : x ∈ D := by
  apply mem_range.mpr
  by_contra! hh
  have ht : v < 2^x := hv.trans_le (Nat.pow_le_pow_right (by decide) hh)
  rw [Nat.testBit_lt_two_pow ht] at hx
  contradiction

theorem bigPaintInj {a b : ℕ} (ha : a < 2^171) (hb : b < 2^171)
    (h : paint a = paint b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hx
    have hx' : x ∈ paint a := mem_filter.mpr ⟨bigBitIn ha hx,hx⟩
    rw [h] at hx'
    exact (mem_filter.mp hx').2
  · intro hx
    have hx' : x ∈ paint b := mem_filter.mpr ⟨bigBitIn hb hx,hx⟩
    rw [← h] at hx'
    exact (mem_filter.mp hx').2

theorem bigPass_iff (k v : ℕ) (hk : k < 2) :
    bigPass k v = true ↔ paint v ∈ bigFamily k := by
  rw [bigPass,Bool.and_eq_true,decide_eq_true_eq,bigFamily_iff k hk]
  constructor
  · rintro ⟨h0,hm⟩
    refine ⟨filter_subset _ _,fun hn => ?_,?_⟩
    · simp [(mem_filter.mp hn).2] at h0
    intro i hi x hx y hy hxv
    rcases hm i hi with e|e
    · have h : (v &&& bigPart k i).testBit x = true := by
        rw [Nat.testBit_and,(mem_filter.mp hxv).2,(mem_filter.mp hx).2]
        rfl
      simp [e] at h
    · have h : (v &&& bigPart k i).testBit y = true := by rw [e,(mem_filter.mp hy).2]
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1,h.1⟩
  · rintro ⟨_,hn,hm⟩
    constructor
    · have h0 : v.testBit 0 ≠ true := fun he => hn (mem_filter.mpr ⟨by decide,he⟩)
      simpa using h0
    intro i hi
    have hd := bigBitBound k (mem_range.mpr hk) i hi
    by_cases he : ∃ x ∈ paint (bigPart k i), x ∈ paint v
    · obtain ⟨x,hx,hv⟩ := he
      right
      apply Nat.eq_of_testBit_eq
      intro y
      rw [Nat.testBit_and]
      cases h : (bigPart k i).testBit y
      · simp
      · have hs := hm i hi x hx y (mem_filter.mpr ⟨bigBitIn hd h,h⟩) hv
        simp [(mem_filter.mp hs).2]
    · left
      apply Nat.eq_of_testBit_eq
      intro y
      rw [Nat.testBit_and]
      cases h : (bigPart k i).testBit y
      · simp
      · have hl := bigBitIn hd h
        have hh : v.testBit y ≠ true := fun hs =>
          he ⟨y,mem_filter.mpr ⟨hl,h⟩,mem_filter.mpr ⟨hl,hs⟩⟩
        simp [hh]

def bigRaw : Finset ℕ := insert 0 (((I \ L).image code) ∪
  (I \ L).image (fun i => code i ^^^ full))

def bigDrop : Finset ℕ := bigRaw.filter fun v => (bigPass 0 v || bigPass 1 v) = true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem bigDropCheck : bigDrop.card = 21 ∧ ∀ v ∈ bigDrop, v < 2^171 := by
  decide +kernel

theorem bigPaintCompl (v : ℕ) : paint (v ^^^ full) = D \ paint v := by
  ext x
  by_cases h : x ∈ D
  · have hx : x < 171 := mem_range.mp h
    have hh : full.testBit x = true := by
      rw [full,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hx
    simp [paint,h,Nat.testBit_xor,hh]
  · simp [paint,h]

theorem bigRaw_iff (V : Finset ℕ) :
    V ∈ bigRaw.image paint ↔ V = ∅ ∨ V ∈ B ∨ ∃ U ∈ B, D \ U = V := by
  rw [bigRaw,image_insert,image_union,image_image,image_image,mem_insert,mem_union]
  have h : paint 0 = ∅ := by simp [paint]
  rw [h]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [Function.comp_apply,bigPaintCompl] at he
    exact ⟨r i,mem_image_of_mem _ hi,he⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ⟨i,hi,by rw [Function.comp_apply,bigPaintCompl]; exact he⟩

theorem bigDrop_eq : bigDrop.image paint = bigUnion \ bigNet := by
  ext V
  have hmem : V ∈ bigDrop.image paint ↔ V ∈ bigUnion ∧ V ∈ bigRaw.image paint := by
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨hr,hb⟩ := mem_filter.mp hv
      rw [Bool.or_eq_true,bigPass_iff 0 v (by decide),bigPass_iff 1 v (by decide)] at hb
      exact ⟨mem_union.mpr hb,mem_image_of_mem _ hr⟩
    · rintro ⟨hv,hr⟩
      obtain ⟨v,hm,rfl⟩ := mem_image.mp hr
      refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hm,?_⟩,rfl⟩
      rw [Bool.or_eq_true,bigPass_iff 0 v (by decide),bigPass_iff 1 v (by decide)]
      exact mem_union.mp hv
  rw [hmem,bigRaw_iff,mem_sdiff,bigNet,mem_filter]
  have hco (S : Finset ℕ) (hs : S ⊆ D) : D \ (D \ S) = S := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun hh => by_contra fun hn => hh.2 ⟨hh.1,hn⟩,
      fun hx => ⟨hs hx,fun hh => hh.2 hx⟩⟩
  constructor
  · rintro ⟨hv,hz|hb|⟨u,hu,rfl⟩⟩
    · exact ⟨hv,fun h => h.2.1.ne_empty hz⟩
    · exact ⟨hv,fun h => h.2.2.1 hb⟩
    · have hs : u ⊆ D := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp hu
        exact filter_subset _ _
      exact ⟨hv,fun h => h.2.2.2 (by rw [hco u hs]; exact hu)⟩
  · rintro ⟨hv,hn⟩
    refine ⟨hv,?_⟩
    by_cases he : V = ∅
    · exact .inl he
    by_cases hb : V ∈ B
    · exact .inr (.inl hb)
    have hc : D \ V ∈ B := by
      by_contra hh
      exact hn ⟨hv,nonempty_iff_ne_empty.mpr he,hb,hh⟩
    exact .inr (.inr ⟨_,hc,hco V (bigUnion_sub hv)⟩)

theorem bigNet_card : bigNet.card = 161771 := by
  have he : (bigDrop.image paint).card = 21 := by
    rw [← bigDropCheck.1]
    apply card_image_iff.mpr
    intro x hx y hy e
    exact bigPaintInj (bigDropCheck.2 x hx) (bigDropCheck.2 y hy) e
  have hs : bigNet ⊆ bigUnion := filter_subset _ _
  rw [bigDrop_eq,card_sdiff_of_subset hs,bigUnion_card] at he
  exact (show ∀ n : ℕ, 161792 - n = 21 → n = 161771 by omega) _ he

end F

/- TinyDefs -/

namespace F
def tinyTags : ℕ := 0x4d499a91351e6a34d459a89350e6a0d66a9a51349e6934d259a49348e690d6699a0f341a682cd049a073406b344ce699cb3392671cce1accf33166624cc39983599a6524ca399435996641cc81acc93186b31d662acc359814942927524ca495492292352435525483a906520aa411481a901aa90a399472a8e451c6a386aa3a8c55188a30d460d5465148a28d450d5455106a206aa2558a50c3550eaa15541aa80941d28325054a08940d280d52849cc939527224e349c3549d262a4c449869306a9324a449469286a92a48349035492ac4a461aa47548aa90d52041cc839507220e341c3541d062a0c441868306a8320a441468286a82a08341035412ac42061aa07540aa80d500398a7310e619cc1a9cc7290e519ca1a9ca720ce40d4e438c3538ea70d4e0ad4e6290c5198a1a98a620cc40d4c4ab0c6186a61d4c2a9835300a419481a9495614a30d4a3a9455286a50558420c3520ea415481a901560eac0d462a8c35182a20d420
def tinyOrd (j t : ℕ) := (tinyTags >>> (15*j + 5*t)) % 32
def tinyBig (j : ℕ) : ℕ :=
  bigBits (tinyOrd j 0) ||| bigBits (tinyOrd j 1) ||| bigBits (tinyOrd j 2)
end F

/- TinyEnum -/

namespace F
open Finset
open scoped Classical

def tinyMass (i : ℕ) : ℕ := (0x80464e103b048050c0810206081020414104 >>> (7*i)) % 128

def tinyMask (J : Finset ℕ) : ℕ := J.fold (· ||| ·) 0 bigBits

def tinyCells (k n : ℕ) : Finset (Finset ℕ) :=
  (powersetCard n ((bigIdx k).filter (fun i => tinyMass i ≤ 7))).filter
    fun J => (∑ i ∈ J, tinyMass i) ≤ 7

def tinyAll : Finset ℕ :=
  (range 2).biUnion fun k => (range 4).biUnion fun n =>
    (tinyCells k n).image tinyMask

set_option maxHeartbeats 3000000 in
theorem tinyFacts : (∀ i ∈ List.range 21, 2 ≤ tinyMass i ∧
    lawWt (bigBits i) = tinyMass i) ∧
    (∑ i ∈ bigIdx 0, tinyMass i) = 165 ∧
    (∑ i ∈ bigIdx 1, tinyMass i) = 91 ∧
    tinyMask (bigIdx 0) = code 170 ^^^ full := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem tinyEnum : (tinyAll \ bigDrop) = (range 193).image tinyBig ∧
    ∀ m ∈ tinyAll, m < 2^171 := by
  decide +kernel

end F

/- TinyFinish -/

namespace F
open Finset
open scoped Classical

theorem tinyPaint (J : Finset ℕ) : paint (tinyMask J) = J.biUnion bigRow := by
  induction J using Finset.induction_on with
  | empty => simp [tinyMask,paint]
  | @insert i J hi ih =>
    have h : tinyMask (insert i J) = bigBits i ||| tinyMask J := by
      unfold tinyMask
      rw [fold_insert hi]
    rw [h,biUnion_insert,← ih]
    ext x
    simp only [paint,bigRow,mem_union,mem_filter,Nat.testBit_or,Bool.or_eq_true]
    exact and_or_left

theorem tinyCellCard {k : ℕ} (hk : k < 2) {J : Finset ℕ} (hj : J ⊆ bigIdx k) :
    (J.biUnion bigRow).card = ∑ i ∈ J, tinyMass i := by
  have hd : (J : Set ℕ).PairwiseDisjoint bigRow := by
    intro i hi j ht he
    refine disjoint_left.mpr ?_
    intro x hx hy
    rw [← bigPart_row hk (hj hi)] at hx
    rw [← bigPart_row hk (hj ht)] at hy
    exact he (bigPart_eq hk (mem_insert_of_mem (hj hi)) (mem_insert_of_mem (hj ht)) hx hy)
  rw [card_biUnion hd]
  apply sum_congr rfl
  intro i hi
  have hl := (bigSmall k (mem_range.mpr (by omega)) i (hj hi)).1
  rw [bigRow,lawWt_eq]
  exact (tinyFacts.1 i (List.mem_range.mpr hl)).2

theorem tinyAll_mem (V : Finset ℕ) :
    V ∈ tinyAll.image paint ↔ V ∈ bigUnion ∧ V.card ≤ 7 := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨k,hk,hn⟩ := mem_biUnion.mp hv
    obtain ⟨n,_,hj⟩ := mem_biUnion.mp hn
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hj
    obtain ⟨hc,hm⟩ := mem_filter.mp hJ
    have hs := (mem_powersetCard.mp hc).1.trans (filter_subset _ _)
    have hl : k < 2 := mem_range.mp hk
    rw [tinyPaint,tinyCellCard hl hs]
    have hf : J.biUnion bigRow ∈ bigFamily k := mem_image.mpr ⟨J,mem_powerset.mpr hs,rfl⟩
    refine ⟨mem_union.mpr ?_,hm⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact .inl hf
    · exact .inr hf
  · rintro ⟨hv,hc⟩
    obtain ⟨k,hk,hf⟩ := bigUnion_mem hv
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hf
    have hs := mem_powerset.mp hJ
    rw [tinyCellCard hk hs] at hc
    have hm : 2 * J.card ≤ 7 := by
      have hle : ∑ _i ∈ J, (2 : ℕ) ≤ ∑ i ∈ J, tinyMass i := by
        apply sum_le_sum
        intro i hi
        have hb := (bigSmall k (mem_range.mpr (by omega)) i (hs hi)).1
        exact (tinyFacts.1 i (List.mem_range.mpr hb)).1
      simpa [mul_comm] using hle.trans hc
    have ht : J ⊆ (bigIdx k).filter (fun i => tinyMass i ≤ 7) := by
      intro i hi
      exact mem_filter.mpr ⟨hs hi,(single_le_sum (f := tinyMass) (fun _ _ => Nat.zero_le _) hi).trans hc⟩
    have hh : J ∈ tinyCells k J.card := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht,rfl⟩,hc⟩
    exact mem_image.mpr ⟨tinyMask J,mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_biUnion.mpr
      ⟨J.card,mem_range.mpr (by omega),mem_image_of_mem _ hh⟩⟩,tinyPaint J⟩

theorem tinyTooLarge {V : Finset ℕ} (hv : V ∈ bigNet) : ¬ (D \ V).card ≤ 7 := by
  intro hc
  obtain ⟨hU,_,_,hD⟩ := mem_filter.mp hv
  rw [card_sdiff_of_subset (bigUnion_sub hU),show D.card = 171 from card_range 171] at hc
  obtain ⟨k,hk,hf⟩ := bigUnion_mem hU
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hf
  have hs := mem_powerset.mp hJ
  rw [tinyCellCard hk hs] at hc
  have he : k = 0 := by
    by_contra hn
    have h1 : k = 1 := by omega
    rw [h1] at hs
    have hb := sum_le_sum_of_subset (f := tinyMass) hs
    rw [tinyFacts.2.2.1] at hb
    omega
  subst k
  have hj : J = bigIdx 0 := by
    refine Subset.antisymm hs ?_
    intro i hi
    by_contra hn
    have hi' := (bigSmall 0 (by decide) i hi).1
    have hl := (tinyFacts.1 i (List.mem_range.mpr hi')).1
    have hu : insert i J ⊆ bigIdx 0 := insert_subset hi hs
    have hb := sum_le_sum_of_subset (f := tinyMass) hu
    rw [sum_insert hn,tinyFacts.2.1] at hb
    omega
  apply hD
  rw [hj,← tinyPaint,tinyFacts.2.2.2,bigPaintCompl]
  have he' : D \ (D \ paint (code 170)) = r 170 := by
    ext x
    simp only [r,paint,mem_sdiff,mem_filter]
    exact ⟨fun hx => ⟨hx.1,by_contra fun hn => hx.2 ⟨hx.1,fun h => hn h.2⟩⟩,
      fun hx => ⟨hx.1,fun h => h.2 hx⟩⟩
  rw [he']
  exact mem_image_of_mem _ (show 170 ∈ I \ L by decide)

theorem tinyBig_eq :
    (bigNet.filter fun V => V.card ≤ 7 ∨ (D \ V).card ≤ 7) =
      (range 193).image (fun j => paint (tinyBig j)) := by
  have h : (range 193).image (fun j => paint (tinyBig j)) = (tinyAll \ bigDrop).image paint := by
    rw [tinyEnum.1,image_image]
    rfl
  rw [h]
  ext V
  constructor
  · intro hv
    obtain ⟨hn,hc⟩ := mem_filter.mp hv
    have hU := (mem_filter.mp hn).1
    have hh := (tinyAll_mem V).mpr ⟨hU,hc.resolve_right (tinyTooLarge hn)⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hh
    refine mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,?_⟩,rfl⟩
    intro hd
    have hm := mem_image_of_mem paint hd
    rw [bigDrop_eq] at hm
    exact (mem_sdiff.mp hm).2 hn
  · intro hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hd⟩ := mem_sdiff.mp hw
    obtain ⟨hU,hc⟩ := (tinyAll_mem (paint w)).mp (mem_image_of_mem _ ha)
    refine mem_filter.mpr ⟨?_,.inl hc⟩
    by_contra hn
    have he : paint w ∈ bigDrop.image paint := by
      rw [bigDrop_eq]
      exact mem_sdiff.mpr ⟨hU,hn⟩
    obtain ⟨v,hv,hp⟩ := mem_image.mp he
    have heq := bigPaintInj (bigDropCheck.2 v hv) (tinyEnum.2 w ha) hp
    exact hd (heq ▸ hv)

end F
