import Conjectures.TriangleLogSaving.Oe02.BridgeMap
import Conjectures.TriangleLogSaving.Oe02.Row

/-!
An assignment witnessing at most six missed rows.  The first two tables
encode mutually inverse permutations, one byte per point.  Each row of the
third table has a bit for each of the 166 allowed columns, followed by a bit
for complementation.  We compare all coordinates with the incidence table
and use minervaowl7's JG13 proof of the interpretation of the column masks.
-/
namespace O3
open OE Finset JG13KPrime

namespace Witness

private def forward : ℕ := 0x12a922a7a6a5a4280ea1a0093a9d9c179a990402969594939291908f102b038b8a1547878685842620112c33197d7c7b0641783f763e1c737271076f5a0f6c1421696867666564636261504c1a5d5c5b6e5958463c55541d52516029374d5f254a4948885745323d427940777543563b9e39384e3635347f4431302f2e2d808d2a4fa327834b2423a86a821f1e53741b5e7e189b16896b13aa818e6da20d0c0b0a9f08707a05988c970100

private def backward : ℕ := 0x12a922a7a6a5a4280ea1a0093a9d9c179a990402969594939291908f102b038b8a1547878685842620112c33197d7c7b0641783f763e1c737271076f5a0f6c1421696867666564636261504c1a5d5c5b6e5958463c55541d52516029374d5f254a4948885745323d427940777543563b9e39384e3635347f4431302f2e2d808d2a4fa327834b2423a86a821f1e53741b5e7e189b16896b13aa818e6da20d0c0b0a9f08707a05988c970100

private def cuts : ℕ := 0xaf4a5b536af31ba9faf690d104c49397c69122b04e123dbc779ca984da2c4da4426b29e4afed82026f027abae006e392a21951c56fa31600e8c895ba1296182c4d7e50dc19ea3ad64c3f8b4b71115032222e8c11ee6fe1607069ed96050b66fd7707403692306db8deeffba64a69f010d17575079744fd631595e148b2cf7713dbe722dce0c04c0fd85978acccff75f0fe4fa1d2d80ff0992504ec262e017505fc1fc026647b731c1c90bfeb23e5b05c00d3dea14260fe48ca9fc22fd98d625f24b974b80ac74fef89f832b312d64ee9c90107abd4d0edf1ff894d951313a580efcb266d522e625072bc416d393be9fe8fd14e2e1522ef158ded4687ac4366f32d1b82d30bd4d789782272900b8a9cc37488965400a08a0014157a0dafdaa6e1b36893ae84a70ff40e73cc18a46745ec0f68b7907ecff585be6f8be8b27b6b1ff791e3362e325d8c6b5e232b17efa355787c918ce0a69b4cc06edc8c5499a72a568fb09cebf877a914b9b409cc4831d2575ac2bba802b45fbe522532f40e9fd79221174819e8e56e179b7a23d2f2e321857b04a59f554ca60470c8c65fac1571cbf755047200b50f7537befaa2d1d87c83c7651f9ded9b42aa466d5911381dd4eb708adf03c8b55065c6fdf491626a64918c2aad7fd6cfe486cb3a46bdf21ca290e77460d7ebe672b66c8157568d26c9f122da9b03a354a011f28556b1dbe19026fa0f84a1ed13e30627f729142c93ccb75074fd0ae456380a07df49b4fe386f32ec8c5f848dba495278e0cea40a13e363fdc035adcdef29580e3b1fb3f933e5d8a15dfc9cec79e310c0b74ccc9dbd6549364c468d34655b5828f19e49fe633e49eb1509090f0ec0978d8c810bc37b0ea84d2cc3f3bc7cbe946ef24def134f82bd4a7fa26878e3fd87bb7651757afea14e0ea0249fe006071f0b4c8b5a60598c71984618277a99fb1850ac1281dc8f5bd8a63a72033bad43a93db6a03c70d37fb05103c14e6e01aab94fb236ec3fa10dc15e067d5582d2bc1bfb2338f6d574cf5dbb1a231be24a53bba7960ee73639391f3e1b6175cde9be379143e60f5df310ff8cd95087c459f6fd497ba555c0feba862bc2b18456a25589edc49cea58dc4e9ac01a9fe57dad9d25c8404caddacd16315433a9e1d136238e00ba68c9c23a48fb155d8e06eda5b7b1ea95b73c0ddafcefd61b0b8d22721b47fa5786812028f0ae05547fb01317a0ef887d090fe98506914b39f96ed596a4b4e39fa8b2a8043f701f1616e4bd6837b630c1ac9d12d8fdade98c01a539e5d42623b4bc4c2f6be80795d984b1f3fa972f677b487922fb97403e1e7bcf12b09b8721760a50d1667786de1dd94c7171d9a79f6bf096de1f8a06b081c64c5d303e84fee7aa034aa749a5f4026d70579f7f075b3187fd42c4a8cd66efbf12cf86923d92bce2917e0bb334b17df662d6af7c662ccb00eb042401ec5c44825343cc735854fb713c6d886f504454270a5b1c47f489791bd7d36f75ef3cc7e41c081926175b29d2aa4000000000000000000000000000000000000000000661390f308dd9be2c0e2e5222d03067372bf8f1c9db319b553323b4a8e74441cb82aa1b41e5ba9be53d2a965d942a8409336e182600c7e5e0866f3e263c60476d1fd6b837169668ff0a8259e82fff69f8d62e3798db526c3e30e17da5de7a94c1b7ca66a6c544eb8e4c62a8a69b20c37603a3b51dab92ec62188fd5abc23aa902e7e9dce314ffac16adddddef9aacf8009c70a382a88b9de1265c2acb4bfc7e099b30fbf43c225f8d657f922dfd24da2aa2836bb528dac480d3c0ac0b88092b2dda0a70f507ec003f356df4c1a4c9b24db47c87be03c70c1d6cbfe2048307964809c5ea14e189dd753e46456be08bd2e5cf9de3ca4f3a571d5b12858329d5e6df450abe788cd5f372f39937d0a07a3e265f7f5773f1494a82ac4f73219373b48c9498ea176ddfc4c5483b2e7a3c341144baa2a90ce24d9f773efd0206f46ccecccba79145a1165b638d728a63153e29a719b21d8c89b0941c5c5c5f69c7a3ce9070d0de88184080fc94d1981d6af88ca473f1b35770d22b70831842586f40f2952da72f197b28fadd4600fa38000000000000000000000000000000000000000003cbb6a0ac5b6dbe41ce7c8080fcb8e622d137d6ba418c612c04ef4b1dc2859ce91dcb62524fc0dd93045dc4a36ecf8033bceef8ae0e8a81c77d66e9095ffa7c104dde5eba70e4dd1b89326a5453f08afb8fc9355346bd7cb8430b851ae82a0c81ff9b7fa83c8509d00000000000000000000000000000000000000000006433a6c29ac07b67675715f49ec603c1ea95d84e4dad437be1ae7445980cb69ca9ea55bcd33c5352ac91db964bbf8b8c7f426eced493b9aaba2e4f9064f902ca8707a423b45fa9b4ce5baea8c460ed93b1519f32a85c17d7090708e6587c2c4e04e880db7a608c2a89476756092274fbbee0d2bbc326f423d130b55c351b3e2de54104e47a7880af2e6f397cb0ae6c514da4cd5eb7ebc85491f7a19436fc74d80000367adc8db20c050af65b641fa6640fadf49b7ef760b5d0828ab510e209e8cfe85f00f028d544622d9de5760c9448efbce768ff63fc20ea60b3e22feef3bba7902cf8eb20fb49e05dabd4dd5cb0f824174139174903eb3fb98aa1c62cf46e9562a2fe36c1508c2136a038fcf559aed7c05a21c6f6f71809f383a627b6eaee9412534c615d315d0c61b98d4a7fcddb6d52d8985ef66688ce6d1ab6de669739a4d82d3cb931c89b4132b8dc494e23e7cf69b276add504fdeaa6cdf2a5f9296006e458fcb63cf55415f4596256e38ca2c700b8f0f64143283a4a7d785f53eab8b8c124fc7ea5a2ab08607471b80fa31bebc5d634d29f1aa98719f39b08dbc2ebd7de62866643721aeaa2208d2e112c2cbd0657fb224459fc80158c0a2ef7208541435e7dbdfdaa624d9eb9e587450442312c5a2e046fca935ad7a0d478db1ed0c54abd927ca30c986cf8ac5eaa4578f9e929975fb7a98490b6578200577d99ff400dc4f6d1ce26088c23639588f72c13b0113f7c0a0bd62ffc4e2735a8fbb26647bcd2ad0a960c05f3154131bf1467e865c99ddc88342d9bac1a20d32c69ece496fc6ca8285ed559b24abfe0465b26e2123ebca20c6b05bd7a340843c5a168d8b530528b091aa64db27e709c071f0ec921ed171b8e509dd66bfa67d1de19ae6d5baafa4595eaee3158cd8bc071ea2d5048eaa7bd59c1074db62f0764cce14d7ad3209ae84e4aa90b3d15fbd2c4f0f93b3bc7208148e624dce4fac9e058d4a024a8f83530dd68f2249629da240080e52793480176011262caa991faa56093b8a1978550d8e8053ff82dd4c65af70d1e270b35fe6e28a4081d5ae87a8eeecf5d52ce9c6f5af459c7abdf9e5c929037aaca8195d3d8e0dcbe097784694dc63c00a6c458b58a895633880d2adbe5b85e1e33d0235ff847e49de32b3255d50624162208980fc73c0c0316fcf6948a5d1db2849086714d2ada2257e877aa8c001697c8c53fab35a3b2ccba70d7acd028e8f9529daa2036d0b9b1278a8e02c41f45052a8e19460ea820c13ec88a79812df30f76a0b72fbf2dfe552bfbd0b11edd569e1d9832713e254e7838bdd7f64c49919ac65924747c7c333b323ef64c9496e80e86112684ca6bc517fcc4d1f971982fb8416d1a568e374deb2a0d2667d72636d03f0317e2f083f7bc079c62d1101972cbfd20d97be873fa5a62a2874619e85a5a0c44df697010aef22ce390785b347263299f7c061f8fd5ec7d75caa65f7081782ca643f1be990c4e359800000000000000000000000000000000000000000dd8c93b60beeb5629b7097a971e45bc8e3f0c17a3c3697d52c0e803ce80f64f0a9dbb21eb45f20beda82ce0166a206a898ee16f581716b40716e5787767855cc0f9ec6d135452b5172c9dbbf2a0628fcf9dac5f8e67d1ffee8710e2f375065947c36bc95c8c02a8153a4875a25ec2493f25595f69a7b7e3afa02bb4d2e193fe82f0a6f287eff7a421123391072c2a2359c87fd744a3587d092d16f642ee2f34db244d10f4331f9f87be9458b572dd3f6bac32f275ce44e65494f3df28dbaae78330200c41ca01e886d7eb415d1217162e3393af4855cac1afd8e7d6d0b557c9cbfcab4194c4ee5e16c7e97d7347fcdb2c4bfa3517f45005b50145069dc927945aa95219e07794f5a5be5409a9f63041a7e3d1c906eaf5d3700483a93f909885c40c79f29390823df8402fc7626eff98c3c9c021f2178ed817f658c368a614537da1c1e433ef527e071abb1d1a1215df2ebb59e8fc015836490db03d7008d636eccd057486c796aa5b238575a14377f9f31fcec6dcc996f9611aaec4fd81b004e31e8a8e59352e62ca630c54998617d5959070038eb58b6a6514b395c2d0b055df6328852a386f4ab4aff6a9a35e6808108fdd80d24f8e000000000000000000000000000000000000000000000000000000000000000000000000000000000005b3f088bd3471d06f140798ae6c028f23406e7a3bcf905b8e69313d36d0bf80859a83abcacdff9c9356afdfbeb2e7b5a103e91891be7d5a112e8a88c44ca4e4872692c5bed3210cca02578eaa880b008babdbe668cf828d7b4e1149c376f0a189dc538335931c8057091171cb2e5e2cdee206f01f27d023b8fb87729c8d4cf189129a0e5f5b3bac145779ad84ffa1a16b3507a469b859ec82a15d158498ab9022015835b7b39bddaf854ee4c701c2df30c5c54b09a1717b85f21954134a2a2fc4b274c4b72e7262d698db1807c7f15ec1a0767f89384c0a50114a169cc011dfb0cfba24d42a28989ba106daf1a48a07a5ebf88646b400ed3de08a383cc4307180339f1b8a8e4916a18df724bac44f6955f9348a04dc1080bb9c9765e76fe5d6b1b77ff0c84ae0b47b488f63d988f9b595cf14a9178bf2a05ca0db651d193db6b00c20c43548324568d66575efb83052348771d25450b49c4db00901c51cc57289f50336af36e134aa4c2790e87eacf0300eef52e03f0cbf236ebf09cd14fee6763d00b5286f697422967eb5dc0433aeb484a92df8cb51d0d098672cf593de0e065f091633921a88fa7e40338612355f2a95a5e295fb42

def perm (x : ℕ) : ℕ := (forward >>> (8*x)) % 256
private def back (x : ℕ) : ℕ := (backward >>> (8*x)) % 256
private def word (i : ℕ) : ℕ := (cuts >>> (167*i)) % (2^167)

private def unpack (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if m.testBit n then n :: unpack m n else unpack m n

def cols (i : ℕ) := unpack (word i) 166
def flip (i : ℕ) := (word i).testBit 166

private def skip (i : ℕ) : Bool :=
  i == 21 || i == 22 || i == 44 || i == 96 || i == 102 || i == 122

def holes : Finset ℕ := {21, 22, 44, 96, 102, 122}

private def checkPerm (x : ℕ) : Bool :=
  decide (perm x < 171) && back (perm x) == x &&
    decide (back x < 171) && perm (back x) == x

private def checkCut (i : ℕ) : Bool :=
  skip i || rangeAll 171 fun x =>
    (xorColMask (cols i) 0).testBit (perm x) == (flip i ^^ (B i).testBit x)

set_option maxRecDepth 8192 in
private theorem checkPerm_ok : rangeAll 171 checkPerm = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkCut_ok : rangeAll 175 checkCut = true := by decide +kernel

private theorem perm_spec {x : ℕ} (hx : x ∈ D) :
    perm x ∈ D ∧ back (perm x) = x ∧ back x ∈ D ∧ perm (back x) = x := by
  have h := (rangeAll_eq_true_iff _ _).mp checkPerm_ok x (mem_range.mp hx)
  simpa only [checkPerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, D,
    mem_range, and_assoc] using h

theorem perm_bij : Set.BijOn perm (↑D : Set ℕ) (↑D : Set ℕ) := by
  refine ⟨fun _ hx => (perm_spec hx).1, ?_, fun x hx => ⟨_, (perm_spec hx).2.2⟩⟩
  intro x hx y hy e
  exact (perm_spec hx).2.1.symm.trans ((congrArg back e).trans (perm_spec hy).2.1)

def assign : ℕ → ℕ := qAt ∘ perm

theorem assign_bij : bij assign :=
  Set.BijOn.comp bij_endpoints perm_bij

private lemma unpack_ok (m n : ℕ) :
    (unpack m n).Nodup ∧ ∀ j ∈ unpack m n, j < n := by
  induction n with
  | zero => simp [unpack]
  | succ n ih =>
    rw [unpack]
    split
    · have hn : n ∉ unpack m n := fun h => (ih.2 n h).false
      refine ⟨List.nodup_cons.mpr ⟨hn, ih.1⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih.2 j hm)
    · exact ⟨ih.1, fun j hj => Nat.lt_succ_of_lt (ih.2 j hj)⟩

private theorem cut_spec {i x : ℕ} (hi : i < 175) (hn : i ∉ holes) (hx : x ∈ D) :
    assign x ∈ cut0 (cols i).toFinset ↔ (flip i ^^ (B i).testBit x) = true := by
  have hs : skip i = false := by simpa [skip, holes, and_assoc] using hn
  have hh := (rangeAll_eq_true_iff _ _).mp checkCut_ok i hi
  rw [checkCut, hs, Bool.false_or] at hh
  have he := eq_of_beq ((rangeAll_eq_true_iff _ _).mp hh x (mem_range.mp hx))
  have hcols := unpack_ok (word i) 166
  have hb : ∀ j ∈ cols i, j < kPrimes := fun j hj => Nat.lt_succ_of_lt (hcols.2 j hj)
  exact (cut0_of_xorColMask (cols i) hcols.1 hb _ rfl (perm x)
    (mem_range.mp (perm_spec hx).1)).trans (by rw [he])

private theorem assigned_mem {i x : ℕ} (hi : i < 175) (hx : x ∈ D) :
    assign x ∈ (row i).image assign ↔ (B i).testBit x = true := by
  rw [← mem_row hi (mem_range.mp hx)]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    exact Set.BijOn.injOn assign_bij (row_sub i hy) hx e ▸ hy
  · exact mem_image_of_mem assign

private lemma equality {A C : Finset ℕ} (ha : A ⊆ Q0) (hc : C ⊆ Q0)
    (h : ∀ x ∈ D, assign x ∈ A ↔ assign x ∈ C) : A = C := by
  ext q
  by_cases hq : q ∈ Q0
  · obtain ⟨x, hx, rfl⟩ := Set.BijOn.surjOn assign_bij hq
    exact h x hx
  · exact iff_of_false (fun hh => hq (ha hh)) (fun hh => hq (hc hh))

theorem realized {i : ℕ} (hi : i < 175) (hn : i ∉ holes) :
    ∃ V ∈ firstCols.powerset, hit assign i V := by
  refine ⟨(cols i).toFinset, mem_powerset.mpr ?_, ?_⟩
  · intro j hj
    exact mem_range.mpr ((unpack_ok (word i) 166).2 j (List.mem_toFinset.mp hj))
  have hc : cut0 (cols i).toFinset ⊆ Q0 := filter_subset _ _
  cases hf : flip i with
  | false =>
    apply Or.inl
    refine equality hc ?_ ?_
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact Set.BijOn.mapsTo assign_bij (row_sub i hx)
    · intro x hx
      rw [cut_spec hi hn hx, assigned_mem hi hx, hf]
      simp
  | true =>
    apply Or.inr
    refine equality hc sdiff_subset ?_
    intro x hx
    have hm : assign x ∈ Q0 := Set.BijOn.mapsTo assign_bij hx
    rw [cut_spec hi hn hx, mem_sdiff, assigned_mem hi hx, hf]
    simp [hm]

end Witness

end O3
