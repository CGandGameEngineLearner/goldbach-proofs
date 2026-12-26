import Mathlib
import Conjectures.TriangleLogSaving.Jg11.Decoder

/- SPDX-License-Identifier: Apache-2.0
The packed binary checks are adapted from Rg02 and Jg11.Forward.
The four new checks below give a canonical labelling for the OH table. -/

open Finset

set_option maxHeartbeats 800000 in
open scoped Classical in
lemma countGraph (S T : Finset ℕ) (a b : ℕ → Fin 16)
    (hs : ∀ i, (S.filter fun x => a x = i).card = (T.filter fun y => b y = i).card) :
    ((S ×ˢ T).powerset.filter fun g => ∃ f : ℕ → ℕ,
      Set.BijOn f (↑S : Set ℕ) (↑T : Set ℕ) ∧
      (∀ x ∈ S, a x = b (f x)) ∧ g = S.image fun x => (x,f x)).card =
      ∏ i : Fin 16, Nat.factorial (S.filter fun x => a x = i).card := by
  let s (i : Fin 16) := S.filter fun x => a x = i
  let t (i : Fin 16) := T.filter fun x => b x = i
  let E := ∀ i : Fin 16, ↥(s i) ≃ ↥(t i)
  let F (e : E) (x : ℕ) : ℕ :=
    if h : x ∈ S then (e (a x) ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩).val else 0
  have spec (e : E) (i : Fin 16) (x : ↥(s i)) : F e x.val = (e i x).val := by
    rcases x with ⟨x,h⟩
    obtain ⟨hx,hi⟩ := mem_filter.mp h
    change a x = i at hi
    subst i
    unfold F
    rw [dif_pos hx]
  have maps (e : E) (x : ℕ) (hx : x ∈ S) : F e x ∈ T ∧ b (F e x) = a x := by
    let u : ↥(s (a x)) := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have hu : F e x = (e (a x) u).val := spec e (a x) u
    rw [hu]
    exact mem_filter.mp (e (a x) u).property
  have bij (e : E) : Set.BijOn (F e) (↑S : Set ℕ) (↑T : Set ℕ) := by
    refine ⟨fun x hx => (maps e x hx).1, ?_, ?_⟩
    · intro x hx y hy he
      have hy' : a y = a x := by
        rw [← (maps e y hy).2, ← (maps e x hx).2, he]
      let u : ↥(s (a x)) := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      let v : ↥(s (a x)) := ⟨y,mem_filter.mpr ⟨hy,hy'⟩⟩
      have h : e (a x) u = e (a x) v := Subtype.ext
        ((spec e _ u).symm.trans (he.trans (spec e _ v)))
      exact congrArg Subtype.val ((e (a x)).injective h)
    · intro y hy
      let v : ↥(t (b y)) := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
      obtain ⟨u,hu⟩ := (e (b y)).surjective v
      exact ⟨u.val,(mem_filter.mp u.property).1,(spec e _ u).trans (congrArg Subtype.val hu)⟩
  have ec : (univ : Finset E).card =
      ∏ i : Fin 16, Nat.factorial (S.filter fun x => a x = i).card := by
    rw [card_univ]
    unfold E
    rw [Fintype.card_pi]
    refine prod_congr rfl fun i _ => ?_
    have hi : Fintype.card ↥(s i) = Fintype.card ↥(t i) := by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact hs i
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hi), Fintype.card_coe]
  rw [← ec]
  symm
  refine card_bij (fun e _ => S.image fun x => (x,F e x)) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, F e, bij e,
      fun x hx => (maps e x hx).2.symm, rfl⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hx,(maps e x hx).1⟩
  · intro e _ d _ he
    funext i
    apply Equiv.ext
    intro u
    have hu := (mem_filter.mp u.property).1
    have hm : (u.val,F e u.val) ∈ S.image (fun x => (x,F d x)) :=
      by rw [← he]; exact mem_image.mpr ⟨u.val,hu,rfl⟩
    obtain ⟨y,_,h⟩ := mem_image.mp hm
    obtain ⟨hy,h⟩ := Prod.mk.inj h
    subst y
    exact Subtype.ext ((spec e i u).symm.trans (h.symm.trans (spec d i u)))
  · intro g hg
    obtain ⟨f,hf,ha,rfl⟩ := (mem_filter.mp hg).2
    let p (i : Fin 16) (x : ↥(s i)) : ↥(t i) :=
      ⟨f x.val,mem_filter.mpr ⟨hf.mapsTo (mem_filter.mp x.property).1,
        (ha x.val (mem_filter.mp x.property).1).symm.trans (mem_filter.mp x.property).2⟩⟩
    have hp (i : Fin 16) : Function.Bijective (p i) := by
      constructor
      · intro x y h
        exact Subtype.ext (hf.injOn (mem_filter.mp x.property).1
          (mem_filter.mp y.property).1 (congrArg Subtype.val h))
      · intro y
        obtain ⟨hy,hi⟩ := mem_filter.mp y.property
        obtain ⟨x,hx,hxy⟩ := hf.surjOn hy
        have hxi : a x = i := (ha x hx).trans ((congrArg b hxy).trans hi)
        exact ⟨⟨x,mem_filter.mpr ⟨hx,hxi⟩⟩,Subtype.ext hxy⟩
    let e : E := fun i => Equiv.ofBijective (p i) (hp i)
    refine ⟨e,mem_univ _,image_congr ?_⟩
    intro x hx
    have h : F e x = f x := spec e (a x) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    exact congrArg (Prod.mk x) h


noncomputable section
namespace OHOne
open Finset PhaseRows JR11Code JG11

def tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
def byteAt (x k : ℕ) : ℕ := (tape / 2^(8*(6*x+k))) % 256
def row (i : ℕ) : Finset ℕ :=
  D.filter fun x => ∃ k ∈ range 6, byteAt x k = i+1

/-- Byte zero is padding. Shifting right removes exactly that bit. -/
def incident (x : ℕ) : ℕ :=
  (2 ^ byteAt x 0 ||| 2 ^ byteAt x 1 ||| 2 ^ byteAt x 2 |||
   2 ^ byteAt x 3 ||| 2 ^ byteAt x 4 ||| 2 ^ byteAt x 5) >>> 1

lemma incident_iff {x : ℕ} (hx : x ∈ D) (i : ℕ) :
    (incident x).testBit i = true ↔ x ∈ row i := by
  rw [row, mem_filter, and_iff_right hx, show range 6 = {0,1,2,3,4,5} by decide]
  simp only [incident, Nat.testBit_shiftRight, Nat.add_comm 1 i, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, exists_mem_insert,
    mem_singleton, exists_eq_left, or_assoc]


def I := range 175
def lost : Finset ℕ := {30,37,47,103,121,173}
def keep := I \ lost
def anchors : Finset ℕ := {0,1,4,5}
def labels : List ℕ := [ 0x2,
  0x1,
  0x2,
  0x3,
  0x4,
  0x8,
  0xe,
  0x4,
  0x0,
  0x5,
  0x5,
  0xa,
  0x9,
  0x5,
  0xa,
  0x4,
  0x9,
  0x0,
  0xc,
  0x8,
  0xe,
  0x7,
  0xd,
  0x5,
  0xe,
  0x3,
  0xa,
  0xb,
  0x0,
  0xd,
  0x4,
  0x1,
  0x2,
  0x9,
  0xc,
  0xc,
  0x8,
  0xd,
  0x8,
  0xa,
  0x1,
  0xb,
  0x4,
  0xf,
  0x5,
  0xb,
  0xa,
  0xc,
  0x0,
  0x2,
  0xd,
  0x1,
  0xd,
  0xd,
  0xb,
  0xb,
  0xf,
  0x7,
  0x6,
  0x7,
  0x5,
  0xb,
  0xc,
  0x6,
  0x0,
  0x8,
  0xe,
  0x9,
  0xf,
  0x3,
  0xe,
  0x7,
  0x8,
  0x1,
  0x9,
  0xf,
  0x2,
  0x3,
  0x9,
  0x9,
  0x6,
  0x3,
  0xc,
  0xf,
  0x1,
  0x1,
  0x7,
  0xc,
  0x7,
  0x8,
  0x1,
  0x6,
  0x6,
  0xf,
  0x8,
  0x0,
  0x4,
  0xa,
  0x3,
  0xa,
  0x9,
  0x5,
  0xd,
  0x6,
  0x5,
  0x2,
  0xb,
  0xc,
  0x3,
  0x6,
  0x3,
  0x4,
  0x6,
  0x0,
  0x8,
  0x3,
  0x2,
  0xe,
  0xc,
  0x4,
  0x2,
  0xa,
  0xc,
  0x6,
  0x0,
  0xd,
  0x1,
  0x3,
  0x7,
  0x2,
  0x0,
  0xa,
  0xb,
  0x6,
  0x2,
  0xd,
  0x5,
  0x5,
  0x1,
  0x0,
  0x1,
  0xd,
  0xb,
  0xa,
  0xd,
  0xb,
  0xb,
  0x3,
  0x9,
  0x0,
  0x4,
  0x0,
  0x6,
  0x9,
  0x3,
  0x7,
  0xe,
  0xd,
  0x4,
  0x7,
  0x6,
  0x6,
  0x8,
  0x3,
  0xa,
  0xa,
  0x3,
  0x6,
  0xe,
  0x3,
  0xe ]
def code (x : ℕ) := labels.getD x 0
def patBits : List ℕ := [ 0x0,
  0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,
  0x8f5610cfe8dc835eb353b8062578204efd9ad1f4af,
  0x2c7f80fb8793c8b0bc776c2e89d43dc75df3030c2a5,
  0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0,
  0x7cb575e5430cce9fc951cb7e66ce4c8a70ecb1590da,
  0x50caf51ec49f062f7526a750ef1a714d2d1fb25527f,
  0x744014e9bd8106aa2264f0fe0499ce8e9f351c46475,
  0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860,
  0x77c9c089709c66c592e47f623e65a08d1dc87bc6e6a,
  0x5bb64072f70fae752e93134cb7b19d4a403b78caccf,
  0x7f3ca1858e11aef079d144e25c322289f211d6d9ac5,
  0xb7cb56c3390a85a5bb5b41c58abec076d24ca9feb0,
  0x2ff6549b4a8ea8df0cf7e3b2b32853c4df0e648c8ba,
  0x389d460cd1d606fb0808f9c3afc6e0382fd6780a1f,
  0x27033597b40360eae7c2d832d17fd1c030d7c993c15 ]
def pattern (i : ℕ) := D.filter fun x => (patBits.getD i 0).testBit x
def codes : List ℕ := [ 0x771e9016795b0ed8168b97f2cdb1d20520aead372cc,
  0x31e9070401f28581481871c9930254b804cec40a4c,
  0x583521647605ee10eb119a4c5457a446a2c94c9704c,
  0x8a9c0a10a90c00598506c842a44038ed304000e0c0,
  0x772a8093489e86c014d267e28d2053c1d3c8a3c5a88,
  0x28a16160b204e025cb10982c3247cd0f8210df98448,
  0x82320f37a0ae000ce525b8c9147b78f12c8e09fa00,
  0x509f94f130126e1e9641dc5cbd4d85c652c6d159640,
  0x2ca9c862b214d0a59a129c2e2a45d52342141f96480,
  0x5822009776aaa6002e527341d501d989f18fec5a7c0,
  0x775d94e7f4996efab2e37f7e5c7dfd867b9bf94f64c,
  0x2f210487c60dc0e2a8d2cb22407c598c721b2ad5ac4,
  0x58bdf106a695ee3dfb132c507e577009a31552080cc,
  0x2e3510064789e8d8a813ab3250f45948a12d6bde28c,
  0x18b571060f85ea1de913a89076d61348a163c34f88c,
  0xb363115768fa8586f91f310d133e104714b6cc5ac4,
  0xbe9f768bb90e16fdbb4bc9c3aef8f5f0fb259d4ac0,
  0x271cb564cd9928fa7181a7be58ba4647e1fb614088c,
  0x2c7014ed3f04888a2a7550be40898f8b7c210fd0c00,
  0x74814466cd8966a7a002abee76dc7f4e617fe1d30cc,
  0x7c29a1e73794c680fb527c6e4cc7f48ef16708d8a80,
  0x530000e50500264020c0404c54a06dc2f263498fe48,
  0x740325f705834682e542686ec5de1dce31a39ec6e44,
  0x279ef166f51b28fd7383173efab3f54ba03d759324c,
  0x77824476f58b66e72682bb6ef7bd9c4e6379661b44c,
  0x500b04748d174622a4008cccc5dc4f422033030ca04,
  0x250125623b014082c38218ae00dfdf0f40a69b0ba04,
  0x53804491c10d06670cc0c34027b820cd927e268304c,
  0x30a80903192a04016c0340099a1a1ccc3e04b17cc8,
  0x8b47560fa08e83f4b011b9c320f8f47021ae20c8c8,
  0x0,
  0x50022191818246204540e860858608cd93729356ac0,
  0x53dfc67cfc1f4ff7b6a51fccef7dcf16ae1bb4c7cc4,
  0x249c5400789c089f0201b7b02209c204038a3187848,
  0x2448b76c0414218a3124043e580a451f2e45c3dd080,
  0x77894483489966c780c26fe2367e328d130c799aa44,
  0x5b3cb160b2108e785a91945c0c23ec06c2901f19cc8,
  0x0,
  0x7d20210003048684499000620482280d00e08584e88,
  0x1bbfd4f17b1aea5f9ed1df9c9fede7cb5268fc4c2c8,
  0x539dd4e3c11d6e7e90c3cf5c3efc758ad0faef15ccc,
  0x501d908139156e189241dcd01ed5abc55264c1cac44,
  0x11610930087381804c3e010911070845386c2d2644,
  0x24143191000128984541c032111209a41082c309204,
  0x7cbcd4e573dc8edf1a59f77e6e89a486336a342e200,
  0x53947102488d2e5d4183a3d036123205834a6c01c04,
  0x53977493f00a6e7fc6435b50b76f9189d29a6a92840,
  0x0,
  0x38ac112491a244515820780bba07a41402a6f4b640,
  0x249ed491c91e48bf14414ff2ab8c42c890f82a80080,
  0x501cb98381153c38514344501c9278e5d076d083c44,
  0x829a1000b10c000d9100c800cc64a00c2660482ac8,
  0x83dd002b395e8399a533c101ad59108c3f4585fec4,
  0x39f7112781f685dc7839f90b377ba88c04ae6cf844,
  0x7c2a88938b9696a01c52a4e28d8013ad91721f18e08,
  0x2fb654124a8ea8df0c93a3b2b3283a44938ef28de08,
  0x58a9fd857e9dd70ffb507fd06e5fa2ad3309b70f204,
  0xbeae578729aa0475fb4370cbb2be51f4f0c6f8b200,
  0x283d94e10291c83a9851ec3c085c0587d1c60706e04,
  0x1eb183081728185143c49098127b841210cc4d08c,
  0x7f17107033036ed8ae81987e95f5c50a42604097e8c,
  0x549fd474c81a4ebf94010fdeef4c460a221ba20ce08,
  0xbb75110728dc85d8f91bb10a375c84841c8261d88c,
  0x2f3eb1908b13a8f85dd104b219b26b888276dfd4a04,
  0x2f3fd4103b96c8db9a91bcb28beda308c1a2124fc48,
  0x53d746ff450f6f57a4e7cb4cf6fc5cda3cebef51284,
  0x531cf581b0900e7bd3c174500e2ba88913568988688,
  0x7fe9d26ece99e7edb8b6affe7e343e5e2d5b671ee44,
  0x2c3dbd008a14d8bad91104b2084e4b68025208de248,
  0x500a8470001206021400844c8d0c4442c2c41013a08,
  0x272880e33184a0c012d2742e18a1d4cf1166cf96880,
  0x18b47502fb888a3f4b133790268bdb0443feac10080,
  0x509fd810c11f5e3d84010f50afd4406982b836d108c,
  0xb2121623385e040cb92b80c18f79c4f01644b0b684,
  0x741c94e630940e9a124bb47e4c09b58621409189448,
  0x7fb67193ca8bcefd4dd36bf2a7361ac913dc366080c,
  0x53c9f76cf498476ff3a6bf5c6e6fa5126f1d37cde88,
  0xb3594028200c87a98930810086c4044c0d08155400,
  0x204f3818220220442608c918834831132450b080,
  0x50030410018766028400284095dc4a41412656cdc04,
  0x10100e18880602080c0ea8c104407cf5354d642a80,
  0x6fb44085f6898cf52ad173626231e989f1d332440cc,
  0x240135e5848440aae140693e404e058f735700db4c0,
  0x2f2b84123a93c0c29e923ca2897dfa4001c6b3ca244,
  0x7c2021018b0486a04910c0ea04826b0052741d96848,
  0x83d94830290881a9853e410084815c493421746600,
  0x7feaf7fff61e87ef7ff6d77aef2bd5debc9bb90cc80,
  0x2ca1c462ca09e0a798128bae3a5c164d401ee3dac84,
  0xbbcd1e3421d885d19d3c71d2a301d87908eaed2444,
  0x2c3fb5f1bb16a8badf5154be99cbefcf10b0c40cdc8,
  0x7fbcf0814a998edd58f1e7f22e3223c9934c285eec4,
  0x770000e3318166c002c2786e14b5f58e996657956c4,
  0x24961491408e289e0445e332b1082088110efb96848,
  0x535f10fb09126e5884e7ccdc95e4178a1860d08c240,
  0x50836910488a5605c5002bc0a7564a2dc34e2202e40,
  0x27088002391100c0128214a208b1db4cc2e28987e40,
  0x7c2344103b03c6838c1018e287ddc30102a2168d884,
  0x240a25930093008245426422811b798cd34296d040c,
  0x2488ed8140193087514057223a1a49ac920ef413ecc,
  0x249ff112411b489dd5038f32abd6f14842ac274b4c4,
  0x2f5cb58b831120fa59e7443218ba59c89c32d7d428c,
  0x5cb74095468fce95ac50eb42e754488db1cba45904c,
  0x27c169eb408970d5c1e66b2e32761cefdfce710600c,
  0x0,
  0x39cb5007098285e53819710382bc904018c7812ec8,
  0x2c6b92ff3613c188be765c3ec955bcd33d87114c284,
  0x5bbefd12ca9abe7f5d9327d0af2a1b65039eeb178c0,
  0x248ac472789e00871602b7aeab09f74fc10e7412400,
  0x532994040515e642b0900c505cfc694120255e8984c,
  0x708bc410c81b462794008ff0af5c0301809a2a0cc0c,
  0x31615f38807287805c3409c91387ecb9054d5098cc,
  0x7c2aa1f2b316a6a05f52946e9d8bdcce02b0518b288,
  0x58a9c585c21de6279950cf403e5c29cdf29e6394c04,
  0x8bcd482cb98883f185327902a881284637ea641288,
  0x7fb43583ca0caefe49d343f234aa3a8990dc618b440,
  0x77c256ff458e07cf24e6637ee7a85dd23fcba089688,
  0x3816564c0cd6067c188ab0c727e4d0fe39861e48c4,
  0x509df1e541dd4e1dd149ef5c6ed62cc6712e2c3d44c,
  0x771735f531466edac7c9d87ed5ef8ccaf2a2dbb6c08,
  0x53836174c1ca6665c588ab4cf7e60d4ea33c7bf90c0,
  0x3002164304020404388100c5023cd032204c0f3488,
  0x0,
  0x82ba1708b92e020dd10ac8c99c66e430372d507c00,
  0x77977110c18b6efdc5812b72b7f6484501bcf3db2c4,
  0x749df583c19c4ebfd1436f722ece39c5d1fe200d488,
  0x53835495f507466fa6c0da50e7fdc98db0ff811decc,
  0x501700163c8f4e10a603b9c0c5559b452303a289e44,
  0x7c3ca5853e9c8e927b51f5e24c0be38533413614e48,
  0x749fc414f4166eb7b6011e62ff4d8945e01d4952480,
  0x7c2ab197061e86887d524572cd021081f207a95ccc8,
  0x539fd0d1401f6e5d94c1cf58bf744588d2ca6c9cacc,
  0x5b3f90b10a12ce589cd1ccd48d64428710840a928c8,
  0x5ba8c440fb9d86671a90b7c82eb9a600c3fa26de684,
  0x5b36105082078e780c910058853044444090119424c,
  0xb2125c38385c062c9d2e80800fe1c81d3b20652e8c,
  0x8aae510fabf80275f10b781ab1bab44035aa389744,
  0x5354356ab8252e7a43a710dd143bbe424c16d1c418c,
  0x5bbfd093c33fee7d9cd34f51bff41081927e7307b04,
  0x8bcd402cbb8883f181327912a88130c43bea452b88,
  0x2c2a8493b33380a21e52d4238999b188d0f20f0770c,
  0x74ded4f3c81b0ebf146347feaf1856ca5a9eb04e28c,
  0x586b84708292c6229c30ac4c8d4c050e49549987c08,
  0x2f600060328180c00ab0302e0031c503c900935884c,
  0x77c06102c88926e541a2a3e236327a0d4b5ae492e44,
  0x534a84728012266214a2844c9d281542ca50d0c2a88,
  0x7408a562b99526a25302b4ee1c9bfe4243b64b09ac4,
  0x582880838b9486201852e4c00c80738d11f019d8a88,
  0x779dd40079986edf9281bff23eede345c36af0dd080,
  0x2ca8e581fa1da0a75b50d7a23a1b8bcc1018e11ba4c,
  0x50977110788b6e1dc701bbd0b757aa09c34e638bac4,
  0x83531812385e818cb51e81010d7488053e2c958e04,
  0x2f2000811b04a0c008d050a210a0c280d2e4cd4bc88,
  0x53975493d98a6e7f84c37bd0b7ecd3c553fcee136c0,
  0xbb475815308885f49d1d31022aa8984d2eeb8de6c8,
  0x5389c062e19d46659282af4c2ef57402433cae0ccc4,
  0x5872147aba82ae2a0e37b0dc9509970a8f96dedee00,
  0x8e64018fa0a80350e341380a301e2408c5e2dc7ec0,
  0x7ceee518ca1b86b75d3407e2af1a0a414c9a39c684c,
  0x5052109989070e280465c0d0859003c99e74800ce8c,
  0x2c7110898a01e8a88875c8b2105442c41e94c6422c4,
  0x7f2200f50a0686c00cd040eec52046c2b08403046c8,
  0x8212183b300e020cb52d80010c7988150765d0acc0,
  0x3975012480f685d84838b90b3743204c04aeecea4c,
  0x2c3431023a01a8984b1390b210139b4802024d5244c,
  0x7f2980833a14e6c09ad25ce21c65b3cdd280c549688,
  0x2c3531028381e8b8c913283210d6180843f45043ccc,
  0x583e94120b12ae1a1c1384d09d885305c2a65f5be40,
  0x7c3735930b86ee9acd53e8f295ce5a89d1245bd6840,
  0x8a34493fa8fe0278e52fb80b35df3c0d31c6304a04,
  0x0,
  0x779ee197749b0ed577c3f762ef33d0c9314fa91e484,
  0xba26191428a80454dd06300a32228c0d1caaf17a48,
  0x5b3f9412ba12ee7a9e931cd09d6dd24982564fcb240,
  0x0,
  0x0 ]
def stripe (i : ℕ) := (D.filter fun x => (code x).testBit i).image q

lemma stripeSub (i : ℕ) : stripe i ⊆ rowset := by
  rw [← imageQ]
  exact image_mono _ (filter_subset _ _)

def tagFold (l : List ℕ) := l.foldr (fun x r => code x ^^^ r) 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma tagCancel : tagFold (List.range 171) = 0 := by decide +kernel

lemma tagFold_eq (i : ℕ) (l : List ℕ) (h : l.Nodup) :
    dig (tagFold l) i = ∑ x ∈ l.toFinset, dig (code x) i := by
  induction l with
  | nil => simp [tagFold, digit_zero]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change dig (code a ^^^ tagFold l) i = _
    rw [digit_xor, ih hl]

lemma stripeEven (i : ℕ) : Even (stripe i).card := by
  rw [stripe,card_image_of_injOn (distinct.mono (filter_subset _ _)),even_iff_two_dvd]
  have h := tagFold_eq i (List.range 171) List.nodup_range
  rw [tagCancel, digit_zero, List.toFinset_range] at h
  simp only [dig] at h
  rw [sum_boole] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h.symm

def tagRead (p : ℕ) (l : List ℕ) :=
  l.foldr (fun x r => (if p^(q x/2) % q x = 1 then 0 else code x) ^^^ r) 0

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma tagZero : ∀ j ∈ range 166, tagRead (p j) (List.range 171) =
    0 := by decide +kernel

lemma dig_tagRead {j} (hj : j ∈ range 166) (i : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, x ∈ D) (hn : l.Nodup) :
    dig (tagRead (p j) l) i =
    ∑ x ∈ l.toFinset, if (code x).testBit i then (bit (q x) j : K) else 0 := by
  obtain ⟨hp,hb,he⟩ := pData (range_mono (by decide : 166 ≤ 169) hj)
  induction l with
  | nil => simp [tagRead, digit_zero]
  | cons x l ih =>
    have hx := hl _ (List.mem_cons_self ..)
    have hq := (mem_filter.mp (points x hx).2).2.2.1
    have ht := power_criterion hp (hb.trans (points x hx).1) hq
    obtain ⟨hnx,hnl⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,sum_insert (by simpa using hnx)]
    change dig ((if p j ^ (q x / 2) % q x = 1 then 0 else code x) ^^^
      tagRead (p j) l) i = _
    rw [digit_xor,ih (fun _ h => hl _ (List.mem_cons_of_mem x h)) hnl]
    congr 1
    unfold bit
    simp only [he,ht]
    split <;> simp [dig]


lemma nullColumn {j : ℕ} (hj : j ∈ range 166) (i : ℕ) :
    (∑ x ∈ stripe i, (bit x j : K)) = 0 := by
  rw [stripe, sum_image (distinct.mono (filter_subset _ _)), sum_filter]
  have h := dig_tagRead hj i (List.range 171) (by intro x hx; simpa [D] using hx) List.nodup_range
  rw [List.toFinset_range, tagZero j hj, digit_zero] at h
  exact h.symm

lemma nullCut {s u : Finset ℕ} (hs : s ⊆ range 166)
    (h : cut s = u ∨ cut s = rowset \ u) (i : ℕ) :
    ((stripe i ∩ u).card : K) = 0 := by
  have hsum : (∑ x ∈ stripe i, ((∑ j ∈ s, bit x j : ℕ) : K)) = 0 := by
    simp only [Nat.cast_sum]
    rw [sum_comm]
    exact sum_eq_zero (fun j hj => nullColumn (hs hj) i)
  simp only [odd_count_cast] at hsum
  rw [sum_boole] at hsum
  have hcut : stripe i ∩ cut s = (stripe i).filter fun x => Odd (∑ j ∈ s, bit x j) := by
    ext x
    simp only [cut, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,stripeSub i h.1,h.2⟩⟩
  rw [← hcut] at hsum
  rcases h with he | he
  · rwa [he] at hsum
  rw [he, ← inter_sdiff_assoc, inter_eq_left.mpr (stripeSub i)] at hsum
  refine Eq.trans ?_ hsum
  apply CharTwo.add_eq_zero.mp
  rw [← Nat.cast_add, card_inter_add_card_sdiff, ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.mp (stripeEven i)


def c (i : ℕ) := codes.getD i 0
def chain (y : ℕ) (l : List ℕ) :=
  l.foldr (fun i v => (if (incident y).testBit i then c i else 0) ^^^ v) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma chainOK : ∀ y ∈ D, y ∉ anchors → chain y (List.range 175) = unit y := by decide +kernel

lemma chain_eval {y : ℕ} (hy : y ∈ D) (x : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (chain y l) x = ∑ i ∈ l.toFinset, if y ∈ row i then dig (c i) x else 0 := by
  induction l with
  | nil => simp [chain, digit_zero]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    change dig ((if (incident y).testBit i then c i else 0) ^^^ chain y l) x = _
    rw [digit_xor, ih hnd]
    simp only [incident_iff hy]
    split <;> simp [digit_zero]

def Law (P : Finset ℕ) := ∀ i ∈ keep, Even (row i ∩ P).card

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma patlaw : ∀ k ∈ range 16, Law (pattern k) := by
  unfold Law
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma lostoff : ∀ i ∈ lost, ∃ j ∈ range 4, ¬ Even (row i ∩ pattern (2^j)).card := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma anchorpat : ∀ S ∈ anchors.powerset, ∃ k ∈ range 16, anchors ∩ pattern k = S := by
  decide +kernel

lemma absent : ∀ i ∈ lost, c i = 0 := by decide +kernel

lemma force_zero (b : ℕ → K) (hb : ∀ i ∈ keep, ∑ y ∈ row i, b y = 0)
    (ha : ∀ y ∈ anchors, b y = 0) {x : ℕ} (hx : x ∈ D) : b x = 0 := by
  calc
    b x = ∑ y ∈ D, (if y = x then (1 : K) else 0) * b y := by
      simp [ite_mul, hx]
    _ = ∑ y ∈ D, ∑ i ∈ range 175, if y ∈ row i then dig (c i) x * b y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      by_cases hya : y ∈ anchors
      · simp [ha y hya]
      have hh := chain_eval hy x (List.range 175) List.nodup_range
      rw [List.toFinset_range, chainOK y hy hya, digit_unit] at hh
      rw [hh, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← sum_filter, ← mul_sum]
      have he : D.filter (fun y => y ∈ row i) = row i := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [he]
      by_cases h : i ∈ lost
      · rw [absent i h, digit_zero, zero_mul]
      rw [hb i (mem_sdiff.mpr ⟨hi,h⟩),mul_zero]

lemma sumLaw {P : Finset ℕ} (h : Law P) (i : ℕ) (hi : i ∈ keep) :
    (∑ x ∈ row i, if x ∈ P then (1 : K) else 0) = 0 := by
  have e : (row i).filter (· ∈ P) = row i ∩ P := by ext; simp
  rw [sum_boole,e,ZMod.natCast_eq_zero_iff]
  exact even_iff_two_dvd.mp (h i hi)

lemma rigid {P : Finset ℕ} (hp : P ⊆ D) (h : Law P) :
    ∃ k ∈ range 16, P = pattern k := by
  obtain ⟨k,hk,he⟩ := anchorpat (anchors ∩ P) (mem_powerset.mpr inter_subset_left)
  refine ⟨k,hk,?_⟩
  let b (x : ℕ) : K := (if x ∈ P then 1 else 0) - (if x ∈ pattern k then 1 else 0)
  have ha (x) (hx : x ∈ anchors) : b x = 0 := by
    have e : x ∈ anchors ∩ pattern k ↔ x ∈ anchors ∩ P := by rw [he]
    simp only [mem_inter,hx,true_and] at e
    simp [b,e]
  have hb (i) (hi : i ∈ keep) : (∑ x ∈ row i, b x) = 0 := by
    unfold b
    rw [sum_sub_distrib,sumLaw h i hi,sumLaw (patlaw k hk) i hi,sub_zero]
  ext x
  by_cases hx : x ∈ D
  · have eqn := sub_eq_zero.mp (force_zero b hb ha hx)
    by_cases h1 : x ∈ P <;> by_cases h2 : x ∈ pattern k <;> simp [h1,h2] at eqn ⊢
  exact iff_of_false (fun h1 => hx (hp h1)) (fun h2 => hx (mem_filter.mp h2).1)

def Realized (u : Finset ℕ) := ∃ s ∈ (range 166).powerset, cut s = u ∨ cut s = rowset \ u
def RightRows (f : ℕ → ℕ) := ∀ i ∈ I, Realized ((row i).image f) ↔ i ∉ lost
def pb (f : ℕ → ℕ) (j : ℕ) := D.filter fun x => f x ∈ stripe j
abbrev Bij (f : ℕ → ℕ) := Set.BijOn f (↑D : Set ℕ) (↑rowset : Set ℕ)
def Aligned (f : ℕ → ℕ) := ∀ j ∈ range 4, pb f j = pattern (2^j)

lemma pbImg {f} (hf : Bij f) (j : ℕ) : (pb f j).image f = stripe j := by
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  · intro ha
    obtain ⟨x,hx,rfl⟩ := hf.surjOn (stripeSub j ha)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ha⟩,rfl⟩

lemma pbCard {f} (hf : Bij f) {s : Finset ℕ} (hs : s ⊆ D) (j : ℕ) :
    (s ∩ pb f j).card = (stripe j ∩ s.image f).card := by
  have h : (s ∩ pb f j).image f = stripe j ∩ s.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨hx,hj⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_image_of_mem _ hx⟩
    · intro ha
      obtain ⟨hj,him⟩ := mem_inter.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp him
      exact mem_image_of_mem _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨hs hx,hj⟩⟩)
  rw [← h,card_image_of_injOn (hf.injOn.mono (inter_subset_left.trans hs))]

lemma pbLaw {f} (hf : Bij f) (hr : RightRows f) (j : ℕ) : Law (pb f j) := by
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨s,hs,h⟩ := (hr i hi).mpr hn
  rw [pbCard hf (show row i ⊆ D from filter_subset _ _) j,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  exact nullCut (mem_powerset.mp hs) h j

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
lemma first : ∀ k ∈ range 16, (pattern k).card = (stripe 0).card → k = 1 := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
lemma pair : ∀ j ∈ range 4, ∀ k ∈ range 16, (pattern k).card = (stripe j).card →
    (pattern k ∩ pattern 1).card = (stripe j ∩ stripe 0).card → k = 2^j := by
  decide +kernel

lemma necessary {f} (hf : Bij f) (hr : RightRows f) : Aligned f := by
  have eqn (j) : (pb f j).card = (stripe j).card := by
    rw [← pbImg hf j,card_image_of_injOn (hf.injOn.mono (show pb f j ⊆ D from filter_subset _ _))]
  have zero : pb f 0 = pattern 1 := by
    obtain ⟨k,hk,he⟩ := rigid (P := pb f 0) (filter_subset _ _) (pbLaw hf hr 0)
    rw [he,first k hk (he ▸ eqn 0)]
  intro j hj
  obtain ⟨k,hk,he⟩ := rigid (P := pb f j) (filter_subset _ _) (pbLaw hf hr j)
  have h := pbCard hf (show pb f j ⊆ D from filter_subset _ _) 0
  rw [pbImg hf, inter_comm (stripe 0),zero,he] at h
  rw [he,pair j hj k hk (he ▸ eqn j) h]

def pivot (i : ℕ) := ([8521,8461,8623,8647] : List ℕ).getD i 0
def A := (range 4).image pivot

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma pivotCheck : ∀ i ∈ range 4, stripe i ∩ A = {pivot i} := by decide +kernel

lemma pivotSub : A ⊆ rowset := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h : pivot i ∈ stripe i ∩ A := by rw [pivotCheck i hi]; simp
  exact stripeSub i (mem_inter.mp h).1

def Checks (u : Finset ℕ) := ∀ j ∈ range 4, Even (stripe j ∩ u).card

lemma recover {s t : Finset ℕ} (hs : Checks s) (ht : Checks t) (h : s \ A = t \ A) : s = t := by
  have e (u : Finset ℕ) (j : ℕ) (hj : j ∈ range 4) :
      (stripe j ∩ (u \ A)).card + (if pivot j ∈ u then 1 else 0) =
        (stripe j ∩ u).card := by
    have aux : (stripe j ∩ u) ∩ A = {pivot j} ∩ u := by
      rw [← pivotCheck j hj]
      ext x; simp only [mem_inter]; tauto
    rw [← inter_sdiff_assoc,← card_sdiff_add_card_inter (stripe j ∩ u) A,aux]
    by_cases hp : pivot j ∈ u
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hp),card_singleton,if_pos hp]
    · have hn : ({pivot j} : Finset ℕ) ∩ u = ∅ := by
        ext x
        simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl,h⟩
        exact hp h
      rw [hn,card_empty,if_neg hp]
  ext x
  by_cases hx : x ∈ A
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have es := e s j hj
    rw [h] at es
    have et := e t j hj
    obtain ⟨m,hm⟩ := hs j hj
    obtain ⟨n,hn⟩ := ht j hj
    by_cases a : pivot j ∈ s <;> by_cases b : pivot j ∈ t <;>
      simp only [a,b,if_true,if_false] at es et ⊢ <;> omega
  have hx' : x ∈ s \ A ↔ x ∈ t \ A := by rw [h]
  simpa [hx] using hx'

def enc (p : Finset ℕ × Bool) := if p.2 then rowset \ cut p.1 else cut p.1

lemma encCut (p : Finset ℕ × Bool) :
    cut p.1 = enc p ∨ cut p.1 = rowset \ enc p := by
  unfold enc
  split
  · right
    ext x
    simp only [mem_sdiff]
    have h : cut p.1 ⊆ rowset := filter_subset _ _
    exact ⟨fun hx => ⟨h hx,fun hn => hn.2 hx⟩,fun hx => by
      by_contra hn; exact hx.2 ⟨hx.1,hn⟩⟩
  · exact Or.inl rfl

def domain (m : Finset ℕ) := m.powerset ×ˢ (univ : Finset Bool)

lemma domainSub {m : Finset ℕ} {p : Finset ℕ × Bool} (h : p ∈ domain m) : p.1 ⊆ m := by
  simp only [domain,mem_product,mem_powerset] at h
  exact h.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma encInj {m : Finset ℕ} (hm : m ⊆ range 166) : Set.InjOn enc (↑(domain m) : Set (Finset ℕ × Bool)) := by
  rintro ⟨s,b⟩ hs ⟨t,d⟩ ht he
  have h1 : s ⊆ range 166 := (domainSub (m := m) (p := (s,b)) hs).trans hm
  have h2 : t ⊆ range 166 := (domainSub (m := m) (p := (t,d)) ht).trans hm
  have h3 : s ⊆ range 169 := h1.trans (range_mono (by decide))
  have h4 : t ⊆ range 169 := h2.trans (range_mono (by decide))
  have e : s = t := by
    ext i
    have e1 := projected_slice ker slice slsub sleven dual h3 (encCut (s,b)) i
    have e2 := projected_slice ker slice slsub sleven dual h4 (encCut (t,d)) i
    rw [he] at e1
    have eqn := e1.symm.trans e2
    have n1 : 167 ∉ s := fun hh => (by decide : 167 ∉ range 166) (h1 hh)
    have n2 : 167 ∉ t := fun hh => (by decide : 167 ∉ range 166) (h2 hh)
    by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [n1,n2,h,k] at eqn ⊢
  subst t
  have hn : cut s ≠ rowset \ cut s := by
    intro hc
    have hx : q 0 ∈ rowset := (points 0 (by decide)).2
    have hq : q 0 ∈ cut s ↔ q 0 ∈ rowset \ cut s := Iff.of_eq (congrArg (q 0 ∈ ·) hc)
    simp only [mem_sdiff,hx,true_and] at hq
    have hn : q 0 ∉ cut s := fun h => hq.mp h h
    exact hn (hq.mpr hn)
  cases b <;> cases d <;> simp [enc,hn,Ne.symm hn] at he ⊢

lemma encValid {m : Finset ℕ} (hm : m ⊆ range 166) {p} (h : p ∈ domain m) : enc p ⊆ rowset ∧ Checks (enc p) := by
  constructor
  · unfold enc
    split
    · exact sdiff_subset
    · exact filter_subset _ _
  intro j _
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  exact nullCut ((domainSub h).trans hm) (encCut p) j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma decodeAll {m : Finset ℕ} (hm : m ⊆ range 166) (hmc : m.card = 166)
    {u : Finset ℕ} (hu : u ⊆ rowset) (hu' : Checks u) : Realized u := by
  let g := fun p => enc p \ A
  have hinj : Set.InjOn g (↑(domain m) : Set (Finset ℕ × Bool)) :=
    fun _ hp _ hq he => encInj hm hp hq (recover (encValid hm hp).2 (encValid hm hq).2 he)
  have hfull : (domain m).image g = (rowset \ A).powerset := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      apply mem_powerset.mpr
      intro x hx
      exact mem_sdiff.mpr ⟨(encValid hm hp).1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · have hc : rowset.card = 171 := by
        rw [← imageQ,card_image_of_injOn distinct,D,card_range]
      have ha : A.card = 4 := by decide
      rw [card_image_of_injOn hinj,card_powerset,card_sdiff_of_subset pivotSub,hc,ha,
        domain,card_product,card_powerset,hmc]
      decide
  have he : u \ A ∈ (domain m).image g := by
    rw [hfull,mem_powerset]
    intro x hx
    exact mem_sdiff.mpr ⟨hu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  obtain ⟨p,hp,ep⟩ := mem_image.mp he
  have eu := recover (encValid hm hp).2 hu' ep
  exact ⟨p.1,mem_powerset.mpr ((domainSub hp).trans hm),eu ▸ encCut p⟩

lemma sufficient {f} (hf : Bij f) (ha : Aligned f) : RightRows f := by
  intro i hi
  have e (j) (hj : j ∈ range 4) :
      (row i ∩ pattern (2^j)).card = (stripe j ∩ (row i).image f).card := by
    rw [← ha j hj,pbCard hf (show row i ⊆ D from filter_subset _ _) j]
  constructor
  · rintro ⟨s,hs,h⟩ hil
    obtain ⟨j,hj,hn⟩ := lostoff i hil
    apply hn
    rw [e j hj,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    exact nullCut (mem_powerset.mp hs) h j
  intro hil
  apply decodeAll (m := range 166) (fun _ h => h) (card_range 166)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hf.mapsTo (mem_filter.mp hx).1
  intro j hj
  rw [← e j hj]
  have hp : ∀ k ∈ range 4, 2^k ∈ range 16 := by decide
  exact patlaw _ (hp j hj) i (mem_sdiff.mpr ⟨hi,hil⟩)

def pack (a b c d : Bool) : Fin 16 :=
  ⟨(if a then 1 else 0) + (if b then 2 else 0) +
    (if c then 4 else 0) + (if d then 8 else 0), by split_ifs <;> decide⟩

lemma pack_eq : ∀ a b c d e f g h : Bool, pack a b c d = pack e f g h ↔
    (a = true ↔ e = true) ∧ (b = true ↔ f = true) ∧
    (c = true ↔ g = true) ∧ (d = true ↔ h = true) := by decide +kernel

def col (P : ℕ → Finset ℕ) (x : ℕ) :=
  pack (decide (x ∈ P 0)) (decide (x ∈ P 1)) (decide (x ∈ P 2)) (decide (x ∈ P 3))

def ca := col (fun j => pattern (2^j))
def cb := col stripe

lemma colEq (x y : ℕ) : ca x = cb y ↔
    ∀ j ∈ range 4, x ∈ pattern (2^j) ↔ y ∈ stripe j := by
  simp only [ca,cb,col,pack_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ j hj
    have hj' := mem_range.mp hj
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  intro h
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

lemma equiv {f} (hf : Bij f) :
    RightRows f ↔ ∀ x ∈ D, ca x = cb (f x) := by
  constructor
  · intro h x hx
    apply (colEq _ _).mpr
    intro j hj
    rw [← necessary hf h j hj,pb,mem_filter,and_iff_right hx]
  intro h
  apply sufficient hf
  intro j hj
  ext x
  by_cases hx : x ∈ D
  · rw [pb,mem_filter,and_iff_right hx]
    exact ((colEq _ _).mp (h x hx) j hj).symm
  exact iff_of_false (fun h' => hx (mem_filter.mp h').1) (fun h' => hx (mem_filter.mp h').1)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma fiberEq : ∀ i : Fin 16, (D.filter fun x => ca x = i).card =
    (rowset.filter fun y => cb y = i).card := by
  rw [← imageQ]
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma countEq : (∏ i : Fin 16, Nat.factorial (D.filter fun x => ca x = i).card) =
    Nat.factorial 6 * (Nat.factorial 9)^2 * (Nat.factorial 10)^6 *
      (Nat.factorial 11)^2 * (Nat.factorial 12)^3 * Nat.factorial 14 * Nat.factorial 15 := by
  decide +kernel

lemma lostSub : lost ⊆ I := by decide

end OHOne

set_option maxHeartbeats 3000000 in
theorem Conjectures.TriangleLogSaving.Oh01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let bij := fun f : ℕ → ℕ => Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)
let hit := fun (f : ℕ → ℕ) i V => cut V = (r i).image f ∨ cut V = Q \ ((r i).image f)
let firstCols := Finset.range 166
let miss := fun f => I.filter fun i => ¬ ∃ V ∈ firstCols.powerset, hit f i V
let graphs := (D ×ˢ Q).powerset.filter fun g =>
  ∃ f, bij f ∧ miss f = {30,37,47,103,121,173} ∧ g = D.image (fun i => (i,f i))
graphs.card = Nat.factorial 6 * (Nat.factorial 9)^2 * (Nat.factorial 10)^6 *
  (Nat.factorial 11)^2 * (Nat.factorial 12)^3 * Nat.factorial 14 * Nat.factorial 15) := by
  intro D I rows nonres bit Q cut tape r bij hit firstCols miss graphs
  classical
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat := Subsingleton.elim _ _
  have eqQ : Q = PhaseRows.rowset := by
    ext y
    simp only [Q, rows, PhaseRows.rowset, Finset.mem_filter] <;> rfl
  have eqr : r = OHOne.row := by
    funext i
    ext x
    simp only [r, OHOne.row, Finset.mem_filter] <;> rfl
  have eqb : bit = PhaseRows.bit := by
    funext p j
    by_cases h : ∃ x : ℕ, x < p ∧ (x*x) % p = (Nat.nth Nat.Prime j) % p
    · simp only [bit, nonres, PhaseRows.bit, h, not_true_eq_false, ite_false, ite_true]
    · simp only [bit, nonres, PhaseRows.bit, h, not_false_eq_true, ite_false, ite_true]
  have eqc : cut = JR11Code.cut := by
    funext V
    ext p
    simp only [cut, JR11Code.cut, Finset.mem_filter, eqQ, eqb] <;> rfl
  have dp : (fun i j : ℕ × ℕ => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (ℕ × ℕ)) := Subsingleton.elim _ _
  have eqhit : hit = (fun f i V =>
      JR11Code.cut V = (OHOne.row i).image f ∨
        JR11Code.cut V = PhaseRows.rowset \ (OHOne.row i).image f) := by
    unfold hit
    rw [eqQ, eqc, eqr, dn]
  have eqMiss (f) : miss f = OHOne.lost ↔ OHOne.RightRows f := by
    have hh (i) : i ∈ miss f ↔ i ∈ OHOne.I ∧ ¬ OHOne.Realized ((OHOne.row i).image f) := by
      simp only [miss,mem_filter,eqhit,OHOne.Realized] <;> rfl
    constructor
    · intro hm i hi
      have h := hh i
      rw [hm,and_iff_right hi] at h
      exact ⟨fun h1 h2 => h.mp h2 h1,fun h1 => Classical.byContradiction fun h2 => h1 (h.mpr h2)⟩
    · intro hr
      ext i
      rw [hh]
      by_cases hi : i ∈ OHOne.I
      · rw [and_iff_right hi,hr i hi,not_not]
      exact iff_of_false (fun h => hi h.1) (fun h => hi (OHOne.lostSub h))
  have eqBij : bij = OHOne.Bij := by
    unfold bij
    rw [eqQ] <;> rfl
  have eqGraphs : graphs =
      ((JR11Code.D ×ˢ PhaseRows.rowset).powerset.filter fun g => ∃ f : ℕ → ℕ,
       Set.BijOn f (↑JR11Code.D : Set ℕ) (↑PhaseRows.rowset : Set ℕ) ∧
       (∀ x ∈ JR11Code.D, OHOne.ca x = OHOne.cb (f x)) ∧
       g = JR11Code.D.image fun x => (x,f x)) := by
    ext g
    simp only [graphs,mem_filter,eqQ,eqBij]
    try rw [dp]
    try rw [dn]
    apply and_congr_right
    intro _
    apply exists_congr
    intro f
    apply and_congr_right
    intro hf
    exact and_congr ((eqMiss f).trans (OHOne.equiv hf)) Iff.rfl
  rw [eqGraphs,countGraph _ _ _ _ OHOne.fiberEq,OHOne.countEq]
