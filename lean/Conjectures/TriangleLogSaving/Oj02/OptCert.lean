import Conjectures.TriangleLogSaving.Oj02.OptCore
namespace OJ.Opt
open Finset Verify

private def generator (i : ℕ) : ℕ := if i ∈ I ∧ i ∉ L then M i else full
private def combine : List ℕ → ℕ
  | [] => 0
  | i :: ks => generator i ^^^ combine ks
private def decode (v : ℕ) := combine ((List.range 176).filter v.testBit)

/- Each word selects retained rows by index, with bit 175 for D.
   The first seven combinations express differences from the reference slot.
   The other combinations express each reference slot plus a listed triple. -/
private def words : List ℕ := [
  0x0, 0x12ce44cdbf7883960570dc41b00deb40d0c0c740a03,
  0x196d60d9bc21b95eaa49eb24978d0051748faf32f4f9, 0x140e195b640554a69e6f8f59b0b67d626f08a443e927,
  0x10f10f5d12ee039d024c2fbed597c2a688a2c1dcb0d, 0x1142eb83403e15df050b7b4e79018c136887ae8be3cc,
  0x0, 0x15d92b404a1109cc7400501382b43f316d9cb1542f15,
  0x15d92b404a1109cef400500386b4bf916d9ca154af15, 0x1cf3480e885c21edbc09f1bac6ab82352a583cfe8cdc,
  0x8605b1bf0ed9c7db001096b774ed2487806873c5996, 0x1d39980f953fe5adf7504732e63853501d1d26eecbc8,
  0x185e911b16ae1cd38975fbbd5bce8fad13989b2292b5, 0x185e911b16ae1cd10975fbad5fce0f0d13988b2212b5,
  0x1174f255d4e334f2417c5a141fd132a9545c1688317c, 0x1ce48937a05235a4316384f1e21f53f63e09bc3a0a66,
  0x1dc86d457ba5bd9d513c093d791f9fc21105b00e0865, 0x11f3008bd98569c5e23ab429e5516898514a9cad059d,
  0x10dfe4f90272e1fc826539e57e51a4ac7e469099079e, 0x180260fbedd374a6d865ae472b395e380490985f5d75,
  0x5e60d59e9c31cd7b49a6d9e1a08893119037fe9fec, 0xbd2b18e1c408db2110278c74092ecc13c58ffefa03,
  0x5e60d59e9c31cd7b49a619e1a08893119037fe9fec, 0x5e60d59ee031cd7b49a649e1a08893119037fe9fe4,
  0x811463b31b4b451253c592efbaba0f37c99015a2f70, 0x506cf874863e830f66569f6fce59b9d13da21cd208b,
  0xcab5e1787489d269d2a2662427a7ca851082642b7a3, 0xd87ba655cbf151ffd75abaed97ab09c7e042a76b5a0,
  0x811463b31b4b453a53c593effab20537c99115aaf70, 0x506cf874863e832766569e6f8e51b3d13da31cda08b,
  0x402706677fde522c0144ba51e8ed08528c4a6909c25, 0x13b2575f3f99c70ed35f887bfb41df73b5d8cf08cb9,
  0xc2cacc98a2ec0113e6cc85fb8fa2699541eac678342, 0x11dbca135871b4a69e4de805096db6b353c02347e315,
  0x1585daa0b16c61b9251005e9f243eea47a94b229e0d5, 0x1587daa0b110604925100579f643eea56a94b229e0dc,
  0x1564916dce48595f7f49842c63ea48fa68c10a298533, 0x1587daa0b1106049251005b9f643eea56a94b229e0dc,
  0x1587daa0b16c6049251005e9f643eea56a94b229e0d4, 0x15a836608b4821e0e13d00560e514d8a6903373259f3,
  0x18bfbfdcf29f7d813264308e091f76e4064017a55608, 0xf1f574ee9a5830a66c4e0f9f27cc920c1896e0cbad,
  0xde67cc8974d045175357ed79869f7fc635bb677c456, 0xdd9da8ec22324d2863c0d7738da380f6f941d88224c,
  0xd3a9143bd7b1dc4dc658c22ad739e506dc1a58847a3, 0xdd9da8ec22324d2863c0db738da380f6f941d88224c,
  0xdd9da8ec25f24d2863c0de738da380f6f941d882244, 0xddbda8ec25f2522863c0de73cda380e7f941d882245,
  0x8bed39a41b2ddacf819b1f8852ce4f26111a0447b31, 0x85d98573eeae4baa24030ad108542ad634418441ede,
  0x8bed39a41b2ddacf819b138852ce4f26111a0447b31, 0x8bed39a41ceddacf819b168852ce4f26111a0447b39,
  0x8bed39a41b2ddae7819b1e8812c64526111b044fb31, 0x194b0d483fff58d30101051c13359f626d52deed8f8,
  0x85d98573eeae4b8224030bd1485c20d634408449ede, 0x8bed39a41b2ddae7819b128812c64526111b044fb31,
  0x8bed39a41ceddae7819b178812c64526111b044fb39, 0x48209073da3cd76d91ca65c981b37ab36db8295714b,
  0x177fb19fca7cc9b6a499104549affa9248095eebd17, 0x194b0d483fff58d30101091c13359f626d52deed8f8,
  0x194b0d48383f58d301010c1c13359f626d52deed8f0, 0x596fc606d0ba14ed849f28022d1106f029d2b2c92d0,
  0x88175dc14dcfd2f0b10c258259f2b016dde0bbb9d2b, 0x12ce44cdbf7883be05f8ddc9f004c942f0c1c348a03,
  0x3e0000000280000010040080a0000010008800, 0x806870219baa018a8562c65df1f713068c8819ea9ca,
  0x92a6370c24d2821c809a1a9441fbd0447c48daaabc9, 0x5bb10a0572fe1171c64f73fdec3b341110aae372bf6,
  0x596fc606d0ba14c5849f29026d190cf029d3b2c12d0, 0x88175dc14dcfd2d8b10c248219faba16dde1bbb1d2b,
  0x985ca3d2b42f03d3d61e00bc7f4601956c08ce62185, 0xcbc9f2eaf46896f1040532966cead6b4559a6863119,
  0x1ab1692d691d50ec31963f1618096052a1a86113ee2, 0x987ca3d2b3ef1cd3d61e09bc3f4601846c08ce6218c,
  0x1cfaf81a4afb12f3a060c990ea96a6b2d59b4346fec, 0xe34bf37f5839165a59815595a9a65f0255b8006def,
  0x12ce44cdbf78839605f8d0c9b00cc342f0c0c340a03, 0x3e00000000000000c000000000000000000800,
  0x12ce44cdb8b8839605f8d5c9b00cc342f0c0c340a0b, 0x3e007c00000000009000000000000000000808,
  0x806870219baa01a28562c75db1ff19068c8919e29ca, 0x92a6370c24d28234809a1b9401f3da447c49daa2bc9,
  0x5bb10a0572fe1159c64f72fdac333e1110abe37abf6, 0x96481f05466c8db673861ce565dc647449534e64463,
  0x987ca3d2b3ef1cd3d61e05bc3f4601846c08ce6218c, 0x987ca3d2b42f1cd3d61e00bc3f4601846c08ce62184,
  0x1cfaf81a4afb12f3a060c590ea96a6b2d59b4346fec, 0xe34bf37f5839165a59819595a9a65f0255b8006def,
  0x1cfaf81a4d3b12f3a060c090ea96a6b2d59b4346fe4, 0xe34bf37f2439165a5981c595a9a65f0255b8006de7,
  0xc9173ee9562c936d46d56969adc0e4556ce239d883f, 0x12ce44cdb8b8839605f8d9c9b00cc342f0c0c340a0b,
  0x3e007c00000000005000000000000000000808, 0xc3b6df0a220d458b306bd149c4ef75a404f2ca305f8,
  0xd17898279d75c61d35930d8074e3b6e6f43209707fb, 0x10623be01d3ee92b6864a72c58778c706c961f6304e2,
  0xddb4bbba7c27c9aac65fe54ad8d6109790c290b7261, 0xddb4bbba7c27c982c65fe44a98de1a9790c390bf261,
  0x4f128f5658f54bb646c5ffde992dc0d3ec8a4a1d1a8, 0x10e242815760c17f716c4ad5dee26b5e72893b66e98c,
  0x1de581bb4181fc3495110c82810d3cec12923515b942, 0x1dc86d7b7ba5bc6d513c093d7d1f9fc20105b00e0064,
  0x10dfe4c70272e00c826539e57a51a4ac6e4690990f9f, 0x192e84b73624fd6fb83a238bb439920c3b9c946b5777,
  0x180260c5edd37556d865ae472f395e381490985f5574, 0x9d9aae8b5a2c1f0462846422654e88b4750bb18be61,
  0xd87ba5b5cbf14effd75abaedd7ab09c6e042a76bda1, 0xd85ba5b5cc3151ffd75ab3ed97ab09d7e042a76bda8,
  0xd66f196239b2c09a72c2a6b4cd316c27c519276d847, 0xd85ba5b5cc3151ffd75abfed97ab09d7e042a76bda8,
  0xd85ba5b5cbf151ffd75abaed97ab09d7e042a76bda0, 0xdaa569b669b54b63958ae11216813b27d93af6d0487,
  0xbddf271f4c08d7ea019ec9262628dc12d08ffa0b7c, 0x185c002e734f449ba32c089ece99d6ab0500afa1c298,
  0x18bf4be30c177d8df97589cb5b3070f4075517a1a777, 0x185c002e734f449ba32c085ece99d6ab0500afa1c298,
  0x185c002e7333449ba32c080ece99d6ab0500afa1c290, 0x101326c0dc67c107fd59f769d492fecb680999057204,
  0x1d04af7ca5b09d662e00c7b1d3dcc5a5074ab9927dff, 0x14a93eec6a9be870454f88256d4322904598be1dead7,
  0x1585da9eb16c6049251005e9f643eea46a94b229e8d4, 0x101326c0dc67c1057d59f779d0927e6b68098905f204,
  0x1d04af7ca5b09d64ae00c7a1d7dc4505074aa992fdff, 0x1c00109d9a2e90741871e5e231b78ebd3c543ecfc151,
  0x1939458e1e2ae926355056c0908d43cf2fcd14afd1cd, 0x142ecc3267fdb547e609661897c378a1408e3438de36,
  0x45e10b3e91dd4efbb5dedecff2e58173954916e03c1, 0xcf73ec219a8acebe663802ba3daf43a409811bc2847,
  0xddbdab0c25f24d2863c0de738da380e6f941d882a44, 0x13919a76a8c2d91c578516342d884ea37d12ca25abc,
  0xd05c33a169d3d4be47d46c75fef57b3601b0e7350c6, 0x13919a76a8c2d934578517346d8044a37d13ca2dabc,
  0x8137ae9a8c105b00d71f0ca06c739ee7015a108f975, 0xde688f769c5045dbe24c792ca46f1ec624eb6733529,
  0xd05c33a169d3d4be47d46075fef57b3601b0e7350c6, 0xd05c33a16e13d4be47d46575fef57b3601b0e7350ce,
  0xd2a2ffa2cc57ce2205043e8a7fdf49c638c8b68e9e9, 0x3da64655122083f3097330a0b3cff20ccfabffe612,
  0x1f280000010000080a0100010008001, 0x92a634ec24d29d1c809a1a9401fbd0457c48daaa3c8,
  0x497f4ec8cd868de7c3b7af341c37f752e06a20321f4, 0x5bb109e572fe0e71c64f73fdac3b341010aae3723f7,
  0x20000007c00000000009000000001000000000008, 0xe14bcd7f2439165a5981c595a9a65e0255b80065e7,
  0x20000007c00000000005000000001000000000008, 0x20000000000000000000000000001000000000000,
  0x2decc03a2441a9c42d05bff812a32e0397851bb927, 0xd3a657c43f31dc817743567ff5c98406cd4a58cb6dc,
  0x8ab2e71f0c978045d3e6d575cf4ac2c79cc80d22b8e, 0x987ca032b3ef03d3d61e09bc7f4601856c08ce6298d,
  0xe34bcd7f5838e65a59815591a9a65f1255b80065ee, 0x1f0000000c004000000100000000001,
  0x7c01f00000009004000000100000000009, 0x92a634ec24d29d34809a1b9441f3da457c49daa23c8,
  0x497f4ec8cd868dcfc3b7ae345c3ffd52e06b203a1f4, 0x5bb109e572fe0e59c64f72fdec333e1010abe37a3f7,
  0x84865bc8f9141120767ec02c95d0a737b9938d24e61, 0x96481ce5466c92b673861ce525dc647549534e64c62,
  0x8ab2e71f0c978045d3e6d975cf4ac2c79cc80d22b8e, 0x987ca032b3ef03d3d61e05bc7f4601856c08ce6298d,
  0x8ab2e71f0b578045d3e6dc75cf4ac2c79cc80d22b86, 0x987ca032b42f03d3d61e00bc7f4601856c08ce62985,
  0xe34bcd7f5838e65a59819591a9a65f1255b80065ee, 0xe34bcd7f2438e65a5981c591a9a65f1255b80065e6,
  0xdbd97a24e9540ffb432db5a05dcc27169c22fa9823d, 0xc9173d09562c8c6d46d56969edc0e4546ce239d803e,
  0x7c01f00000005004000000100000000009, 0xd1789bc79d75d91d35930d8034e3b6e7f4320970ffa,
  0x12ce472dbf789c9605f8dcc9f00cc343f0c0c340202]

private def slots : List ℕ := [30,37,47,103,121,173,175]
private def targets :=
  (slots.map (fun i => M i ^^^ M (base i)) ++
  (choices 30).map (fun n => M 30 ^^^ n)) ++
  (choices 175).map (fun n => M 175 ^^^ n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem certified : targets = words.map decode := by decide +kernel

open scoped Classical

private theorem valid_comb {W : Finset ℕ} (hW : W ∈ laws)
    {w : ℕ} (hw : ∀ x ∈ D, w.testBit x = true ↔ x ∈ W)
    (ks : List ℕ) : dot (combine ks) w = false := by
  obtain ⟨hs, he, hb⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hs
  induction ks with
  | nil =>
    have h : ∀ x ∈ D, (0 : ℕ).testBit x = true ↔ x ∈ (∅ : Finset ℕ) := by simp
    exact (dot_spec hsub h hw).mpr (by simp)
  | cons i ks ih =>
    have hgen : dot (generator i) w = false := by
      unfold generator
      split
      · rename_i hh
        rw [dot_spec hsub (original hh.1) hw]
        exact hb _ (mem_image.mpr ⟨i,mem_sdiff.mpr hh,rfl⟩)
      · rw [dot_spec hsub full_eq hw, inter_eq_right.mpr hsub]
        exact he
    rw [combine,dot_add,hgen,ih]
    rfl

private theorem valid_target {W : Finset ℕ} (hW : W ∈ laws)
    {w : ℕ} (hw : ∀ x ∈ D, w.testBit x = true ↔ x ∈ W)
    {v : ℕ} (hv : v ∈ targets) : dot v w = false := by
  rw [certified] at hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact valid_comb hW hw _

theorem reduce_slot {W : Finset ℕ} (hW : W ∈ laws)
    {w : ℕ} (hw : ∀ x ∈ D, w.testBit x = true ↔ x ∈ W)
    {i : ℕ} (hi : i ∈ G) (n : ℕ) :
    dot (M i ^^^ n) w = dot (M (base i) ^^^ n) w := by
  have hs : ∀ j ∈ G, j ∈ slots := by decide +kernel
  have ht : M i ^^^ M (base i) ∈ targets :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨i, hs i hi, rfl⟩))))
  have he := valid_target hW hw ht
  rw [dot_add] at he
  rw [dot_add,dot_add]
  cases e : dot (M i) w <;> cases f : dot (M (base i)) w <;>
    simp_all only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.true_eq_false, not_false_eq_true]

theorem reference {W : Finset ℕ} (hW : W ∈ laws)
    {w : ℕ} (hw : ∀ x ∈ D, w.testBit x = true ↔ x ∈ W)
    {j : ℕ} (hj : j ∈ [30,175]) {n : ℕ} (hn : n ∈ choices j) :
    dot (M j ^^^ n) w = false := by
  apply valid_target hW hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨n, hn, rfl⟩))))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨n, hn, rfl⟩))

end OJ.Opt
