import Conjectures.TriangleLogSaving.Oe02.HiChoose
import Conjectures.TriangleLogSaving.Oe02.PopProof
import Conjectures.TriangleLogSaving.Oe02.Triples

namespace OE.Hi
open Finset
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


def g (i : ℕ) : ℕ := (0x426021d21e1000243293e0521114b11c030aacde0008a9ad29c50340d61e0fc4aa827f54739836d49f8d0243217e00aa6040c526290dd1661d0b6f4474de979026828c002c110340133003a0110ca9e05c52e70f34098884e005aa010114f004160689a5293292e490580184d8c1a058302468e137088c332c4269852646ee000a8f10070b8a00d531037113a03a848c18ce508b590504e2e48084009a8a14043946443886059d19625b40bfb10f1c44a215c58d65813aea78429b9b03833aa0145e81b1ce93026cb051e4a7df2d92171b1203eb44839cf5667918285f5383979c7aabff47a26c7410652062a6a0cf290d0b587173720a1df7409c0d5fe5e0a00d0002350720010003b18c0102810233f4b0e0fdba80ebbabf24f1240fe2d7d54ef1e70fa757d644bdcb98157357848aa481ac5a5ab9d814e0f4f0d4ea25f77800606b02e081101486b2a42000175391a01d30c3d72053203a500c00040439318342000171e783a7718524187d0ba00ed30286ac456866cf306a7f1f13519c598005214038484010c308998800478f010082232546901c8c316e081002a86fda4004407f381b9102ef6cb6058452a48303802a0bf1a05041358639751b5da0ae40eefaa42c1c240fe8d2cfcc95274786e66654693b10174148968a0a81a02f5e291100903cc1dcac79a7ab041542a041e44080ae10481332465813878c93cbb840a5d53d546a9a17e1107ec77cfb2132dceb3fe16e481fbb08c2031e42ae2dec500d1bb24a666460c30eb6032b94b739f3e04a96da7c95d9fdf28633e4d564fcd0353ebcef3a3c01fa7b4fd38f5bf3f1e67d1b2cd4080a598744220ca15515078222ccc8ba24461122461340b45a861888c00529da0a08244de4863650400f032806035837028800a43725311000b98c89a4aa5c474906c428ace2d500940d7426338353aa8a545847ceeb20edd037de68ba1561b5fea27cf97df34d5a1162f7a0185da9d201d20256ac3078ac4b73c2302251a462f5807ca1a771f8a810537bf7055883f9823be8773bb91033ba84893a0d03f21135d28f598868d46dca7681120a7fd4c82169217f542e3652adb9ed280912eac812c091005bb8a14000036d290260c0d8c719154638b04839fe1d340da6855d5cbef08bb665d85514a60a1a7900fb299a1271903520eb9b3291988f82f9c14732b520bff5264e1eb217e59f77646adb68b037010b3c6f841bb9a9f2081642d62dbc50a60f72c03177407603588129a1463938c000d3921d8948c7bf4560a42988313067f01eee365d0a12da7fc1bb3cbeb1ee2d0978f29403d150202202a07c00d68240c8218d2235111e6c9c81c5f0ba248d2022eac007c675f31727b15453cc06103220097318aa04006d27100d1a191cc31646157e5b06c400bc728500800d7c211183432c9addc821e7c740d0884f02708810116b082134689ad3bbf9352860880c4f0f1981c2002e9e12e869523dee3a86311a56ec8217147431aa685a8601b91dd1eda543e3e27f9470b043f6b6a02f490b5aa939a2b93dc938561cd60447220bddd5e002aba17f14d6a476cdb9340e3e0b8f12eec195407ab8ed50200b6c3b866cd0d247b995715910402f654db30e2a85f067ff019b329d4c19f02c263f7000d343d27131c001a6e8fb18308f1f073a0cf186c5600840110240300020040222103119d048982214f8681f5600f3ccd50228b5b1bc07dd0d92616d57b8d23402f6549f71a2a85f0677f211f3a9f0c03f2a4b49d6903f984dc13a1522a217f4918f500ec2f5e8db5df5200d2f867d0749810757b9b8036d986332ffa378fbbcc141a0483c513022c3201d40d9b2e14410c724408e88102207671620000468a120d8183940722ea8e70b9b05d5817ce365408a2cec6c0bf75361145b51ac3ea52027b80d1e5e8205d58265e17ae0e09088baac6e6d642054019204910400a01130b4c80282120e621a356c817535a97820c812c3f5da95004fcb8e9cce02129aa06bf01bbf27490e12dcbbf1393cb8d1bf9f8d081a720ca2238c01624100436914306081d6bd42008ac826c1a5dbae249d20a56ad207cce4f7078af7d65000f890380002200400044008a20042020714e02868832652016aa9830011907f00a2923044984b9325a44d9ec220effa7d404eb611757473437af98b6bfc28a9f6d5a024f6a69a029044f8a25630d55842a4088040c7744d010114a50140480a80c8481440cc00cef2a41fe9c2b01bfa9fefaf4903f6cdfbf3bd79a2d87fd535973ef000d873cc230ae068116fc2724421deaf4d0953c82081c1709b24a50022aac501c275d1ada771171251868027ed43a38b2a85b1437b4959b29b3024f0449049ea06ee43768985d0a1cbffd40922ccf10dbb9ab8d455c0054f68de021606b0d0f6e50017eebab4a30f51a140171fadca0417027eaba350a5db724c16cc725a260c0000404449480001000c038842802701a02ea5a56d80251284c8221801421241c289118621cd5dd1c1c9b4005c54512629a06a1486ae43473128218fb1d51d1480d0207080747002806c348699021247c9a03336d49832101c77948c04083da5b8940e59fcdb0eca02ecc007ada97a629410be2ddba229d753c309fd495ed74d60fdd0979e68ba5561adeea37cf965975b7b3762ad6c04470803c6c3002a9841fc01d03d70021a673b472d0203005771a2604086027a01d1e5f408b36c4201b0b05aea9f66984d0bf4cdff03966dbe9963b83c54ac440d7e01e3e3e9a1c25ab6fa3665971d3d3c799da54c09df6a6bbccd552f8b69fbcc7fd4ebe2b9f17b0784d829ed4d57952085f1649d498eba98689b2ac123fe990179a94698f1103e60b78f2a54102305219768d668004d00082212220c0026604100000881b0850c69c1481e5203c184d102283521a865990caa7a7833fcbb1983ebd6b97872c14f96fe5e95ab6de296dc4e0d76703073dea209124d0beab035d21765c9408031cbe49c320454501d06a1a06a022fac4543304033c6bbe936d2008a90d0f864341861e4fd820c23c4e309ec7a9356582abc89579f2f04586587e81fbe5e2e8f1e8c9a9d41252ea86470d494bf0c173b2b4edb6684040965e168606058599c4e100170e086c358b1e751e81aaa612c0807aa0266494641ac01ac5c4b1601320967f57c24dc80543daf3148181a436fd914408b99ea3ca4a82feeb002a050e93c0d2210097d502a108272162d58ff7f560027009004610004400034112b11850b819a8a4706c0d46b1204a84087884c024a35c4010f10100efae55021575c10060485bc549c819026e4d81d08096e1d0204ec283e725510b40c6fa3228353a48079c156883f203ffd3e5c363a07f59f7fc72ed3e962f7e2b89c39e02a550dcbc1900402bf22b43c481c5630e06cc8baf8829ff59709b2685ff543ec91fbee5a80b1e6d58f192006c2848921510340023072981108415c4f8653e0a413ab517926ca82bc50d89a6fee20dd24b6bb4756e800dee021023c640ad84dc68495221aaee12391546b903aae936099ab14555922584fba21a2ee1e0e90a8da04c442b80b854080ca784011a3441a82ffcaba615600701a4a8e3a0c0150eb9c614c80f6d9b3501e8fae841d5b0cba4ed7022e2ed37c079f31da61996741e800011cd46040b0281b10c1a61d1a08644f01485adf7d104ff4b3a8325d0a5aaebdc01bbdc1190fedc952386007f7732c03e3e87e43ffb464e930d7b4741b95abfe414f6a7bbcb9242f8b25ef6ef5d6cb61d8164d3eec4827cb4ad49b8ac5a5075e79558aa6383fd2c6ddbdb801c680347005c00b0c6c3101668be6999c01b0069c40ed1d3850202a17d01478870c8a9121d46294c6610411f4a0a1ee9542d1b0cda486cc4c1a410d0aa1a62d00eae11a08d2a045553e2480bb021b408d865d74638016ceb827005103e86a3a13144171fd2a58927909a00baf03e5e26bc11659d1fe32ed969a0c772bda463a81b5c06e9e9960205b7a2e44e5f2d3e29f518ceeaf501c054e98048002e00ec411c220845cf5c52b0be4a0243f29ae73e4d4b52c97f933fbdb6d03e2c1ade2b100273518821c0206c402e1274a820d90c000079ba74811110ea82e1502032ac300468d1326099b2e598e01000a94f1c8b2202a1540669d990847cbd35c4cde7d8012fa92a6384d03f2c93f021f79fc1106745a95b1100c580bc5e1a825411b274e3604861f7c483291bc5c01e1e01d1c413022cb531c435db2c92707c02a8281900e377d930eae18fc77c7919b34fadd99d04623cf03040443221154c0808a80d343224c57102688c5b9e920f0950f8e6bc813c1a98c657cee6491bb599a9727f0054708038487002a9801f001d03d48021e66266f0c8203001779eae040860a7b81d1e5f308b3ec61a4b480368a828f3c1503e1d336522e7130499c25db3f7b02012686bdcde100034db97c15231fe32af3b0e5ebec811f1aab04cd542d2289d2cc68d53fa4b1907fa27218121218178c0a000c3d872801043abcc914ac460e9b050281ae7210808b0c84b310c7cb2d0261cc543d9060351d438d400207d8c9e40418a2e6022b09c25029881c5e069bc9d2022cb612fc4d5f2dbe2e87452edca4027e84bb783288521677d6858929d382dcce048cd7203eea8b8f385903f0d7b7531c79b4e8a5ad912728d60a3b855806488155540a9023ee8870078d810b7eac00ae50c6fc98041829f2eb40a441d5c67f7c46464b8021fa39541724950d549ce01c9e60890f0688da5f730755812ce375408a2da46e03f743e388c2d4c213794448000090322880002688c0050014533053b90c380800000000000000000000000000000000000000000000e140ed2928c0058274498d62c5468bfe24be4c52106d529f2e0b700942df8ae391273cb1fb91c4e5604a0ffb0051c46a21545ac65c03ae870110aab8f429b6c00000000000000000000000000000000000000000000dcfdef7990381f5367f69c7a8bbfeb7fe84f470b90646816ee29580830db4b60987cba31c605c595e4b00e81829c05020115036900118a88423acb98088e32038090902040306060c015030833242700e622ec7008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (i * 171)) % 2^171
def c (i : ℕ) : ℕ := (0x5feca936951d51be19efc7656650a789be1cc9191742df2d5b0ce42a1696ed6d07162afb01db4932a7fac3be4e044b84e3362c9723fb11f32d0468ee43de37355343217e09826640c5a628ccd5e61f4eafe2d5d5860f96aebca86199d3f92a396fccd9c9914e1d962b21b560fe5048e84b386a784e73423537cd270b187d29b4124570fbbc8f0042aba12bd775c1dfe1d9155709b050000000000000000000000000000000000000000000 >>> (i * 171)) % 2^171
def w (i : ℕ) : ℕ := (0x525a505652565a504e5a5a5058545600 >>> (i * 8)) % 256
def shortRows : List (List ℕ) := [[164], [1, 22], [2, 8], [4, 10], [6, 7], [27, 72], [27, 116], [28, 38], [28, 174], [29, 46], [31, 113], [31, 124], [31, 172], [33, 94], [34, 82], [35, 162], [35, 163], [36, 169], [37, 55], [37, 100], [37, 154], [38, 174], [39, 64], [39, 151], [41, 69], [42, 128], [43, 59], [43, 130], [44, 47], [48, 120], [49, 161], [50, 57], [50, 134], [50, 137], [52, 158], [53, 62], [53, 98], [53, 117], [54, 71], [54, 138], [55, 100], [55, 154], [56, 103], [57, 134], [57, 137], [58, 86], [58, 142], [59, 130], [61, 84], [61, 108], [62, 98], [62, 117], [63, 132], [64, 151], [68, 80], [68, 101], [68, 126], [68, 156], [71, 138], [72, 116], [73, 165], [74, 125], [74, 160], [75, 129], [79, 148], [80, 101], [80, 126], [80, 156], [84, 108], [86, 142], [92, 104], [93, 166], [98, 117], [100, 154], [101, 126], [101, 156], [105, 107], [105, 141], [106, 119], [106, 155], [107, 141], [110, 136], [113, 124], [113, 172], [119, 155], [122, 152], [123, 139], [124, 172], [125, 160], [126, 156], [134, 137], [140, 143], [153, 173], [162, 163]]



def tags (n : ℕ) : List ℕ :=
  if n = 86 then [1,10,12]
  else if n = 90 then [5,6,9,14]
  else if n = 80 then [4,8,13]
  else if n = 82 then [11,15]
  else if n = 84 then [2]
  else if n = 88 then [3]
  else if n = 78 then [7]
  else []

set_option maxRecDepth 10000 in
lemma g_spec : ∀ i ∈ I, g i = G i := by decide +kernel

lemma c_spec : ∀ i ∈ range 8, c i = C i := by decide +kernel

lemma w_spec : ∀ i ∈ L, w i = pop (T i) ∧ (i ≠ 0 → i ∈ tags (w i)) := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma short_pair : ∀ i ∈ I, ∀ j ∈ I, i < j → ep i = ep j → [i,j] ∈ shortRows := by
  decide +kernel

lemma short_spec {l : List ℕ} (hp : l.Pairwise (· < ·)) (hb : ∀ i ∈ l, i ∈ I)
    (hn : 0 < l.length) (hl : l.length ≤ 2) (he : fold ep l = 0) : l ∈ shortRows := by
  cases l with
  | nil => simp at hn
  | cons i l =>
    have hi := hb i (by simp)
    cases l with
    | nil =>
      have ho : ∀ x ∈ I, ep x = 0 → [x] ∈ shortRows := by decide +kernel
      exact ho i hi (by simpa [fold] using he)
    | cons j l =>
      have hj := hb j (by simp)
      have hij := (List.pairwise_cons.mp hp).1 j (by simp)
      have hl0 : l = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at hl
        omega
      subst l
      exact short_pair i hi j hj hij (Nat.xor_eq_zero_iff.mp (by simpa [fold] using he))

def mask (l : List ℕ) : ℕ := l.foldr (fun i y => 2 ^ i ||| y) 0

lemma mask_bit (l : List ℕ) (i : ℕ) : (mask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    change (2 ^ a ||| mask l).testBit i = true ↔ i ∈ a :: l
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, ih]
    tauto

lemma mask_eq {l : List ℕ} {y : ℕ} (hy : y < 2^175)
    (he : l.toFinset = support y) : mask l = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mask_bit, ← List.mem_toFinset, he, support, mem_filter, I, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by
    by_contra! hn
    rw [Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hn))] at h
    contradiction, h⟩⟩

lemma g_fold (l : List ℕ) (hb : ∀ i ∈ l, i < 175) : fold g l = fold G l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change g i ^^^ fold g l = G i ^^^ fold G l
    rw [g_spec i (mem_range.mpr (hb i (by simp))), ih fun j hj => hb j (by simp [hj])]

structure Atom where
  t : ℕ
  z : ℕ
  y : ℕ
deriving DecidableEq

def obj (U Y : ℕ → ℕ) (i : ℕ) : Atom := ⟨i,U i,Y i⟩

def atomsAt (base y : ℕ) : List Atom :=
  (List.range 8).flatMap fun j =>
    let z := base ^^^ c j
    (tags (pop z)).map fun t => ⟨t,z,y⟩

def cells (l : List ℕ) : List Atom := atomsAt (fold g l) (mask l)

def zs : List Atom := cells []

def ss : List Atom := shortRows.flatMap cells

lemma cell_mem (h : Model U Y S) {i : ℕ} (hi : i < 16) (hi0 : i ≠ 0)
    {l : List ℕ} (hn : l.Nodup) (he : l.toFinset = support (Y i)) :
    obj U Y i ∈ cells l := by
  have hb (t : ℕ) (ht : t ∈ l) : t < 175 := by
    have hl := List.mem_toFinset.mpr ht
    rw [he] at hl
    exact mem_range.mp (h.ssub (h.sub i hi hl))
  obtain ⟨⟨j,hj,hz⟩,_⟩ := h.lift i hi l hn he
  obtain ⟨hw,ht⟩ := w_spec i (mem_range.mpr hi)
  have hpop : pop (U i) = w i := by rw [hw, pop_eq, pop_eq, h.weight i hi]
  unfold cells atomsAt
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩
  dsimp only
  rw [g_fold l hb,c_spec j (mem_range.mpr hj),← hz,hpop, mask_eq (h.ybound i hi) he]
  exact List.mem_map.mpr ⟨i,ht hi0,rfl⟩

lemma zs_mem (h : Model U Y S) {i : ℕ} (hi : i ∈ Z Y) (hi0 : i ≠ 0) :
    obj U Y i ∈ zs := by
  obtain ⟨hi,hz⟩ := mem_filter.mp hi
  apply cell_mem h (mem_range.mp hi) hi0 (List.nodup_nil)
  simp [hz,support]

lemma few_elem (h : Model U Y S) {i n : ℕ} (hi : i ∈ few Y n) :
    i < 16 ∧ i ≠ 0 ∧ Y i ≠ 0 ∧ count (Y i) ≤ n := by
  obtain ⟨hi,hn,hc⟩ := mem_filter.mp hi
  exact ⟨mem_range.mp hi, by rintro rfl; exact hn (yi0 h), hn, hc⟩

lemma triple_mem (h : Model U Y S) {i : ℕ} (hi : i ∈ few Y 3) :
    ∃ l ∈ triples 0, obj U Y i ∈ cells l ∧ l.length = count (Y i) := by
  obtain ⟨hi,hi0,hn,hc⟩ := few_elem h hi
  let l := (support (Y i)).sort (· ≤ ·)
  have he : l.toFinset = support (Y i) := by simp [l]
  have hp : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hnd : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have hl : l.length = count (Y i) := by simp [l,count]
  refine ⟨l, mem_triples 0 l hp ?_ (by rw [hl]; exact count_pos h hi hn) (hl.trans_le hc)
    (h.lift i hi l hnd he).2, cell_mem h hi hi0 hnd he, hl⟩
  intro j hj
  have hmem := List.mem_toFinset.mpr hj
  rw [he] at hmem
  exact mem_range.mp (h.ssub (h.sub i hi hmem))

lemma ss_mem (h : Model U Y S) {i : ℕ} (hi : i ∈ few Y 2) :
    obj U Y i ∈ ss := by
  obtain ⟨hi,hi0,hn,hc⟩ := few_elem h hi
  let l := (support (Y i)).sort (· ≤ ·)
  have he : l.toFinset = support (Y i) := by simp [l]
  have hp : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hnd : l.Nodup := hp.imp (fun h => ne_of_lt h)
  have hl : l.length = count (Y i) := by simp [l,count]
  refine List.mem_flatMap.mpr ⟨l, short_spec hp ?_ (by rw [hl]; exact count_pos h hi hn)
      (hl.trans_le hc) (h.lift i hi l hnd he).2, cell_mem h hi hi0 hnd he⟩
  intro j hj
  have hmem := List.mem_toFinset.mpr hj
  rw [he] at hmem
  exact h.ssub (h.sub i hi hmem)

end OE.Hi
