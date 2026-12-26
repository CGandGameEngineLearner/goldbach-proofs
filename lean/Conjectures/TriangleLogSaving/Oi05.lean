import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Parity
import Conjectures.TriangleLogSaving.Jg13.Incidence
import Conjectures.TriangleLogSaving.Jg13.Expand
import Conjectures.TriangleLogSaving.Jg13.Rank
import Conjectures.TriangleLogSaving.Jg13.Totals

/- SPDX-License-Identifier: Apache-2.0
   OI05. The four parity laws give nine possible common points.
   Separation leaves only 64. For this point we certify the tests,
   then give two positive integer signals proving a nonlinear ambiguity. -/

namespace OI
open Finset
def D := range 171
def I := range 175
def lost : Finset ℕ := {30,37,47,103,121,173}
def keep := I \ lost
def tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
def row (i : ℕ) := D.filter fun x =>
  ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
def bits (m : ℕ) := D.filter fun x => m.testBit x
def law (k : ℕ) := ([0x0, 0x7f3ca1858e11aef079d144e25c322289f211d6d9ac5, 0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a, 0x5bb64072f70fae752e93134cb7b19d4a403b78caccf, 0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0, 0x27033597b40360eae7c2d832d17fd1c030d7c993c15, 0x7cb575e5430cce9fc951cb7e66ce4c8a70ecb1590da, 0x389d460cd1d606fb0808f9c3afc6e0382fd6780a1f, 0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860, 0x2c7f80fb8793c8b0bc776c2e89d43dc75df3030c2a5, 0x77c9c089709c66c592e47f623e65a08d1dc87bc6e6a, 0x8f5610cfe8dc835eb353b8062578204efd9ad1f4af, 0xb7cb56c3390a85a5bb5b41c58abec076d24ca9feb0, 0x744014e9bd8106aa2264f0fe0499ce8e9f351c46475, 0x2ff6549b4a8ea8df0cf7e3b2b32853c4df0e648c8ba, 0x50caf51ec49f062f7526a750ef1a714d2d1fb25527f] : List ℕ).getD k 0

abbrev r := row
def tab (a i : ℕ) := if i ∈ lost then insert a (row i) else row i
noncomputable def lin (U : Finset ℕ) (w : ℕ → ℝ) := ∑ i ∈ D, if i ∈ U then -w i else w i
def sep (U : Finset ℕ) (x y : ℕ) := (x ∈ U ↔ y ∉ U)
open scoped Classical in
def separation (a : ℕ) :=
  let h := tab a
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (I.filter fun i => sep (h i) x y ∧ sep (h i) x z).card ∧
    ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
    2 ≤ (I.filter fun i => sep (h i) x y ∧ ¬ sep (h i) z t).card
end OI

/- Certificate for the source-side elimination over the field of two elements.
Each column of the transposed elimination matrix is stored as one natural number.
The entry with index zero corresponds to an unused byte of the original tape.
The six bytes in every block are distinct, and their columns sum to the
corresponding standard vector, adjusted at the four free points 0, 1, 4, 5. -/

namespace OI
open Finset

namespace Source

def weights : List ℕ := [
  0x0,
  0x771e9016795b0ed8168b97f2cdb1d20520aead372cc,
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
  0x0
]


def column (j : ℕ) := weights.getD j 0

def indices (x : ℕ) : List ℕ :=
  (List.range 6).map fun j => (tape / 2 ^ (8 * (6 * x + j))) % 256

def combine (a b c d : Bool) : ℕ :=
  (if a then law 1 else 0) ^^^ (if b then law 2 else 0) ^^^
  (if c then law 4 else 0) ^^^ (if d then law 8 else 0)

def adjust (x : ℕ) : ℕ :=
  combine (decide (x = 0)) (decide (x = 1)) (decide (x = 4)) (decide (x = 5))

def accumulate (l : List ℕ) : ℕ := l.foldr (fun j w => column j ^^^ w) 0

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem certificate : ∀ x ∈ D, (indices x).Nodup ∧
    (∀ j ∈ indices x, j < 176) ∧
    accumulate (indices x) = 2 ^ x ^^^ adjust x := by decide +kernel

theorem freeChoices : ∀ a b c d : Bool, ∃ k ∈ range 16, combine a b c d = law k := by
  decide +kernel

theorem missing : ∀ i ∈ lost, column (i+1) = 0 := by decide +kernel

def digit (w y : ℕ) : ZMod 2 := if w.testBit y then 1 else 0

theorem digit_add (v w y : ℕ) :
    digit (v ^^^ w) y = digit v y + digit w y := by
  simp only [digit, Nat.testBit_xor]
  cases v.testBit y <;> cases w.testBit y <;> decide

theorem digit_zero (y : ℕ) : digit 0 y = 0 := by simp [digit]

theorem digit_unit (x y : ℕ) : digit (2 ^ x) y = if x = y then 1 else 0 := by
  simp only [digit, Nat.testBit_two_pow, decide_eq_true_eq]

theorem digit_choice (a : Prop) [Decidable a] (m y : ℕ) :
    digit (if a then m else 0) y = if a then digit m y else 0 := by
  by_cases ha : a <;> simp [ha, digit_zero]

theorem accumulate_digit (l : List ℕ) (hl : l.Nodup) (y : ℕ) :
    digit (accumulate l) y = ∑ j ∈ l.toFinset, digit (column j) y := by
  induction l with
  | nil => simp [accumulate, digit_zero]
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change digit (column a ^^^ accumulate l) y = _
    rw [digit_add, ih hn]

theorem expand (x y : ℕ) (hx : x ∈ D) :
    digit (accumulate (indices x)) y =
    ∑ j ∈ range 176, if j ∈ indices x then digit (column j) y else 0 := by
  obtain ⟨hn, hb, _⟩ := certificate x hx
  rw [accumulate_digit _ hn, ← sum_filter]
  have h : (indices x).toFinset = (range 176).filter (fun j => j ∈ indices x) := by
    ext j
    simp only [List.mem_toFinset, mem_filter, mem_range]
    exact ⟨fun hj => ⟨hb j hj, hj⟩, fun hj => hj.2⟩
  rw [h]

theorem indices_row (U : Finset ℕ) (hU : U ⊆ D) (i : ℕ) :
    U.filter (fun x => i+1 ∈ indices x) = row i ∩ U := by
  ext x
  by_cases hx : x ∈ U
  · simp [hx, row, hU hx, indices]
  · simp [hx]

theorem vanish (U : Finset ℕ) (hU : U ⊆ D)
    (h : ∀ i ∈ keep, Even ((row i ∩ U).card)) (y : ℕ) :
    ∑ x ∈ U, digit (accumulate (indices x)) y = 0 := by
  calc
    _ = ∑ x ∈ U, ∑ j ∈ range 176,
        if j ∈ indices x then digit (column j) y else 0 :=
          sum_congr rfl (fun x hx => expand x y (hU hx))
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro j hj
      cases j with
      | zero =>
        have hz : column 0 = 0 := by decide +kernel
        simp [hz, digit_zero]
      | succ i =>
        rw [← sum_filter, indices_row U hU, sum_const, nsmul_eq_mul]
        by_cases hi : i ∈ lost
        · rw [missing i hi, digit_zero, mul_zero]
        · have hk : i ∈ keep := mem_sdiff.mpr ⟨mem_range.mpr
            (Nat.lt_of_succ_lt_succ (mem_range.mp hj)), hi⟩
          have hz : ((row i ∩ U).card : ZMod 2) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (h i hk))
          rw [hz, zero_mul]

def packed (U : Finset ℕ) : ℕ :=
  combine (decide (0 ∈ U)) (decide (1 ∈ U)) (decide (4 ∈ U)) (decide (5 ∈ U))

theorem sum_adjust (U : Finset ℕ) (y : ℕ) :
    ∑ x ∈ U, digit (adjust x) y = digit (packed U) y := by
  simp only [adjust, packed, combine, digit_add, digit_choice, decide_eq_true_eq,
    sum_add_distrib, sum_ite_eq']

theorem equivalent (U : Finset ℕ) (hU : U ⊆ D)
    (h : ∀ i ∈ keep, Even ((row i ∩ U).card)) (y : ℕ) :
    y ∈ U ↔ (packed U).testBit y = true := by
  have e : ((if y ∈ U then 1 else 0) : ZMod 2) + digit (packed U) y = 0 := by
    have eq := vanish U hU h y
    have hsum : (∑ x ∈ U, digit (accumulate (indices x)) y) =
        ∑ x ∈ U, ((if x = y then 1 else 0 : ZMod 2) + digit (adjust x) y) := by
      apply sum_congr rfl
      intro x hx
      rw [(certificate x (hU hx)).2.2, digit_add, digit_unit]
    rw [hsum, sum_add_distrib, sum_ite_eq', sum_adjust] at eq
    exact eq
  unfold digit at e
  by_cases hu : y ∈ U <;> cases hb : (packed U).testBit y <;> simp [hu, hb] at e ⊢

end Source

theorem force (U : Finset ℕ) (hU : U ⊆ D) (_he : Even U.card)
    (h : ∀ i ∈ keep, Even ((row i ∩ U).card)) :
    ∃ k ∈ range 16, U = bits (law k) := by
  obtain ⟨k, hk, eq⟩ := Source.freeChoices (decide (0 ∈ U)) (decide (1 ∈ U))
    (decide (4 ∈ U)) (decide (5 ∈ U))
  refine ⟨k, hk, ?_⟩
  change Source.packed U = law k at eq
  rw [← eq]
  ext x
  rw [bits, mem_filter, ← Source.equivalent U hU h x]
  exact ⟨fun hx => ⟨hU hx, hx⟩, And.right⟩

end OI

/- SPDX-License-Identifier: Apache-2.0
   Byte incidence as in OE06; the packed parity proof follows JG11.Decoder.
   After inserting point 64 we verify all sixteen relations on all rows.
   A three-coordinate witness distinguishes each row from every other. -/
namespace OI
open Finset

def B := keep.image row
open scoped Classical in
noncomputable def laws := D.powerset.filter fun W =>
  Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
def allowed (U : Finset ℕ) := ∀ W ∈ laws, Even (U ∩ W).card
def passes (a : ℕ) :=
  (∀ i ∈ lost, a ∉ row i) ∧ (I.image (tab a)).card = 175 ∧ (∀ i ∈ I, allowed (tab a i))

namespace LawCheck
open Source (digit digit_add digit_zero)

def byteAt (x j : ℕ) := (tape / 2^(8*(6*x+j))) % 256
def rawCol (x : ℕ) : ℕ :=
  (2 ^ byteAt x 0 ||| 2 ^ byteAt x 1 ||| 2 ^ byteAt x 2 |||
   2 ^ byteAt x 3 ||| 2 ^ byteAt x 4 ||| 2 ^ byteAt x 5) >>> 1

lemma rawCol_iff {x : ℕ} (hx : x ∈ D) (i : ℕ) :
    (rawCol x).testBit i = true ↔ x ∈ row i := by
  rw [row, mem_filter, and_iff_right hx, show range 6 = {0,1,2,3,4,5} by decide]
  simp only [rawCol, byteAt, Nat.testBit_shiftRight, Nat.add_comm 1 i, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, exists_mem_insert,
    mem_singleton, exists_eq_left, or_assoc]

def addRows : ℕ := 0x20000000000002000080000000000000802040000000
lemma adds : ∀ i ∈ I, addRows.testBit i = true ↔ i ∈ lost := by decide +kernel
def col (a x : ℕ) := if x = a then rawCol x ||| addRows else rawCol x

lemma col_iff {x i : ℕ} (hx : x ∈ D) (hi : i ∈ I) (a : ℕ) :
    (col a x).testBit i = true ↔ x ∈ tab a i := by
  by_cases h : x = a
  · rw [col, ite_eq_left h, Nat.testBit_or, Bool.or_eq_true, rawCol_iff hx, adds i hi]
    by_cases e : i ∈ lost <;> simp [tab, e, h]
  · rw [col, ite_eq_right h, rawCol_iff hx]
    by_cases e : i ∈ lost <;> simp [tab, e, h]

lemma free64 : ∀ i ∈ lost, 64 ∉ row i := by
  have h : ∀ i ∈ lost, ¬ (rawCol 64).testBit i = true := by decide +kernel
  exact fun i hi => fun hw => h i hi ((rawCol_iff (by decide : 64 ∈ D) i).mpr hw)

def masked (m x : ℕ) := if m.testBit x then col 64 x else 0
def total (m : ℕ) (l : List ℕ) := l.foldr (fun x r => masked m x ^^^ r) 0

lemma project (i m : ℕ) (l : List ℕ) (h : l.Nodup) :
    digit (total m l) i = ∑ x ∈ l.toFinset, digit (masked m x) i := by
  induction l with
  | nil => simp [total, digit_zero]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    change digit (masked m a ^^^ total m l) i = _
    rw [digit_add, ih hl]

lemma asCard (i m : ℕ) (hi : i ∈ I) :
    digit (total m (List.range 171)) i = ((tab 64 i ∩ bits m).card : ZMod 2) := by
  rw [project i m _ List.nodup_range, List.toFinset_range]
  change (∑ x ∈ D, digit (masked m x) i) = _
  have eqs : (∑ x ∈ D, digit (masked m x) i) =
      ∑ x ∈ D, if x ∈ tab 64 i ∩ bits m then (1 : ZMod 2) else 0 := by
    apply sum_congr rfl
    intro x hx
    by_cases e : m.testBit x = true
    · simp only [masked, e, ite_true, digit, col_iff hx hi, mem_inter, bits, mem_filter,
        hx, and_self, and_true]
    · simp [masked, e, digit_zero, bits]
  rw [eqs, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have he : D.filter (fun x => x ∈ tab 64 i ∩ bits m) = tab 64 i ∩ bits m := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_filter.mp (mem_inter.mp h).2).1)
  rw [he]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma checksum : ∀ k ∈ range 16, (bits (law k)).card % 2 = 0 ∧
    total (law k) (List.range 171) = 0 := by decide +kernel

lemma patched (i : ℕ) (hi : i ∈ I) (k : ℕ) (hk : k ∈ range 16) :
    Even (tab 64 i ∩ bits (law k)).card := by
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← asCard i _ hi, (checksum k hk).2, digit_zero]

lemma in_laws (k : ℕ) (hk : k ∈ range 16) : bits (law k) ∈ laws := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_, ?_⟩
  · exact Nat.even_iff.mpr (checksum k hk).1
  · intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    have h := patched i (mem_sdiff.mp hi).1 k hk
    rwa [tab, ite_eq_right (mem_sdiff.mp hi).2] at h

lemma all_rows (i : ℕ) (hi : i ∈ I) : allowed (tab 64 i) := by
  intro W hw
  obtain ⟨hwD, he, h⟩ := mem_filter.mp hw
  obtain ⟨k,hk,rfl⟩ := force W (mem_powerset.mp hwD) he
    (fun j hj => h (row j) (mem_image_of_mem _ hj))
  exact patched i hi k hk

/-- A positive pair and a negative coordinate select one row. -/
def marks : List (ℕ × ℕ × ℕ) := [
  (10, 13, 0),
  (0, 4, 9),
  (1, 3, 2),
  (2, 7, 0),
  (105, 111, 0),
  (28, 80, 6),
  (74, 76, 0),
  (67, 89, 3),
  (64, 72, 6),
  (5, 7, 2),
  (1, 2, 0),
  (0, 4, 73),
  (6, 8, 0),
  (85, 110, 3),
  (31, 73, 0),
  (41, 63, 0),
  (33, 36, 10),
  (26, 62, 29),
  (3, 10, 0),
  (1, 11, 2),
  (6, 16, 0),
  (0, 4, 50),
  (2, 25, 1),
  (32, 49, 0),
  (8, 17, 6),
  (38, 45, 0),
  (133, 167, 85),
  (103, 167, 32),
  (123, 161, 41),
  (96, 161, 8),
  (64, 126, 0),
  (81, 169, 8),
  (115, 166, 33),
  (77, 166, 38),
  (106, 153, 33),
  (61, 153, 38),
  (100, 148, 26),
  (55, 64, 0),
  (110, 163, 85),
  (73, 163, 31),
  (108, 154, 26),
  (69, 154, 2),
  (120, 151, 85),
  (49, 151, 32),
  (114, 165, 10),
  (65, 165, 2),
  (99, 164, 74),
  (46, 64, 0),
  (118, 170, 74),
  (82, 170, 8),
  (117, 168, 64),
  (70, 168, 6),
  (98, 147, 67),
  (51, 147, 38),
  (90, 140, 64),
  (40, 140, 2),
  (116, 149, 64),
  (48, 149, 2),
  (113, 139, 28),
  (32, 139, 49),
  (105, 134, 111),
  (28, 134, 80),
  (125, 157, 74),
  (75, 157, 41),
  (102, 144, 67),
  (68, 144, 33),
  (107, 156, 67),
  (66, 156, 33),
  (87, 122, 64),
  (62, 122, 26),
  (128, 159, 105),
  (86, 159, 31),
  (104, 155, 64),
  (71, 155, 26),
  (95, 130, 41),
  (17, 130, 8),
  (93, 141, 33),
  (56, 141, 38),
  (83, 135, 26),
  (53, 135, 2),
  (85, 138, 110),
  (31, 138, 73),
  (84, 127, 26),
  (25, 127, 2),
  (79, 146, 41),
  (54, 146, 8),
  (78, 145, 33),
  (45, 145, 38),
  (76, 129, 74),
  (8, 129, 17),
  (97, 162, 74),
  (39, 162, 8),
  (94, 143, 67),
  (38, 143, 45),
  (64, 124, 72),
  (2, 124, 25),
  (101, 137, 67),
  (60, 137, 38),
  (88, 136, 64),
  (59, 136, 2),
  (119, 160, 105),
  (92, 160, 28),
  (112, 158, 64),
  (64, 91, 6),
  (89, 131, 67),
  (36, 131, 33),
  (72, 121, 64),
  (26, 121, 62),
  (111, 152, 105),
  (80, 152, 28),
  (109, 150, 74),
  (63, 150, 41),
  (74, 142, 76),
  (41, 142, 63),
  (67, 132, 89),
  (33, 132, 36),
  (23, 34, 10),
  (36, 37, 10),
  (15, 33, 10),
  (13, 44, 10),
  (10, 25, 13),
  (0, 17, 4),
  (8, 11, 0),
  (4, 16, 0),
  (6, 14, 0),
  (9, 39, 1),
  (21, 38, 1),
  (12, 46, 1),
  (1, 32, 3),
  (3, 43, 1),
  (27, 49, 2),
  (2, 5, 7),
  (18, 59, 2),
  (19, 20, 2),
  (7, 22, 2),
  (7, 10, 5),
  (5, 38, 7),
  (59, 61, 5),
  (16, 55, 5),
  (30, 42, 5),
  (1, 29, 2),
  (14, 25, 1),
  (3, 40, 1),
  (2, 11, 1),
  (18, 35, 1),
  (45, 50, 0),
  (12, 19, 0),
  (0, 15, 4),
  (9, 22, 0),
  (4, 57, 0),
  (8, 46, 6),
  (6, 13, 8),
  (17, 20, 6),
  (27, 37, 6),
  (24, 39, 6),
  (34, 63, 3),
  (10, 19, 3),
  (21, 35, 3),
  (3, 33, 10),
  (22, 36, 3),
  (1, 5, 11),
  (44, 79, 1),
  (18, 23, 1),
  (14, 15, 1),
  (11, 41, 1),
  (29, 50, 6),
  (16, 47, 6),
  (6, 26, 16),
  (37, 72, 6),
  (88, 100, 6),
  (0, 31, 4),
  (24, 42, 0),
  (9, 27, 0),
  (12, 64, 0),
  (4, 7, 0)
]
def isolate (x y z : ℕ) :=
  let u := col 64 x &&& col 64 y
  u &&& (u ^^^ col 64 z)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma marked : ∀ i ∈ I,
  let t := marks.getD i (0,0,0)
  t.1 ∈ D ∧ t.2.1 ∈ D ∧ t.2.2 ∈ D ∧ isolate t.1 t.2.1 t.2.2 = 2^i := by
  decide +kernel

lemma isolate_iff {x y z i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hi : i ∈ I) :
    (isolate x y z).testBit i = true ↔
    x ∈ tab 64 i ∧ y ∈ tab 64 i ∧ z ∉ tab 64 i := by
  rw [← col_iff hx hi, ← col_iff hy hi, ← col_iff hz hi]
  simp only [isolate, Nat.testBit_and, Nat.testBit_xor]
  cases (col 64 x).testBit i <;> cases (col 64 y).testBit i <;>
    cases (col 64 z).testBit i <;> decide

lemma distinct : (I.image (tab 64)).card = 175 := by
  have h : Set.InjOn (tab 64) (↑I : Set ℕ) := by
    intro i hi j hj hrow
    obtain ⟨hx,hy,hz,h⟩ := marked i hi
    have w := (isolate_iff hx hy hz hi).mp (by rw [h, Nat.testBit_two_pow]; simp)
    rw [hrow] at w
    have eq := (isolate_iff hx hy hz hj).mpr w
    rwa [h, Nat.testBit_two_pow, decide_eq_true_eq] at eq
  rw [card_image_of_injOn h, I, card_range]

/-- Inserting a point outside the original row changes its intersection
    parity precisely when the new point belongs to the test set. -/
lemma agreement {U V : Finset ℕ} {a b : ℕ} (ha : a ∉ U) (hb : b ∉ U)
    (ea : Even (insert a U ∩ V).card) (eb : Even (insert b U ∩ V).card) :
    (a ∈ V ↔ b ∈ V) := by
  have cardIns (p : ℕ) (hp : p ∉ U) :
      (insert p U ∩ V).card = (U ∩ V).card + (if p ∈ V then 1 else 0) := by
    by_cases hv : p ∈ V
    · have eq : insert p U ∩ V = insert p (U ∩ V) := by
        ext x
        by_cases e : x = p <;> simp [e, hv]
      rw [eq, card_insert_of_notMem (fun h => hp (mem_inter.mp h).1), ite_eq_left hv]
    · have eq : insert p U ∩ V = U ∩ V := by
        ext x
        by_cases e : x = p <;> simp [e, hv]
      rw [eq, ite_eq_right hv, Nat.add_zero]
  rw [cardIns a ha, Nat.even_iff] at ea
  rw [cardIns b hb, Nat.even_iff] at eb
  by_cases e : a ∈ V <;> by_cases f : b ∈ V <;>
    simp only [e,f,ite_true,ite_false,iff_self] at ea eb ⊢ <;> omega

def witness (a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if a = 2 then (91,2,26,168) else
  if a = 28 then (46,28,52,150) else
  if a = 32 then (17,8,32,75) else
  if a = 105 then (164,99,105,13) else
  if a = 113 then (46,52,113,150) else
  if a = 124 then (169,81,124,5) else
  (169,81,a,11)

def single (a x y z : ℕ) := (col a x ^^^ col a y) &&& (col a x ^^^ col a z)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16384 in
lemma check : ∀ a ∈ D, a ≠ 0 →
    (∀ k ∈ range 16, (law k).testBit a = (law k).testBit 64) → a = 64 ∨
    (let w := witness a
     w.1 ∈ D ∧ w.2.1 ∈ D ∧ w.2.2.1 ∈ D ∧
      w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2.1 ∧ w.2.1 ≠ w.2.2.1 ∧
      single a w.1 w.2.1 w.2.2.1 = 2^w.2.2.2) := by decide +kernel

lemma single_iff {x y z i : ℕ} (a : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hi : i ∈ I) :
    (single a x y z).testBit i = true ↔
    sep (tab a i) x y ∧ sep (tab a i) x z := by
  simp only [sep, ← col_iff hx hi, ← col_iff hy hi, ← col_iff hz hi, single,
    Nat.testBit_and, Nat.testBit_xor]
  cases (col a x).testBit i <;> cases (col a y).testBit i <;>
    cases (col a z).testBit i <;> decide
end LawCheck
open LawCheck

theorem passes64 : passes 64 := ⟨free64, distinct, all_rows⟩

open scoped Classical in
theorem unique64 (a : ℕ) (ha : a ∈ D) (hp : passes a) (hs : separation a) : a = 64 := by
  have hn : a ≠ 0 := by
    have h := hp.1 121 (by decide)
    exact fun he => h (he.symm ▸ (by decide +kernel : 0 ∈ row 121))
  have agree : ∀ k ∈ range 16, (law k).testBit a = (law k).testBit 64 := by
    intro k hk
    have e : 30 ∈ lost := by decide
    have ea := hp.2.2 30 (by decide) _ (in_laws k hk)
    have eb := patched 30 (by decide) k hk
    rw [tab, ite_eq_left e] at ea eb
    have h := agreement (hp.1 30 e) (free64 30 e) ea eb
    simp only [bits, mem_filter, ha, show 64 ∈ D by decide, true_and] at h
    exact Bool.eq_iff_iff.mpr h
  rcases check a ha hn agree with eq | ⟨hx,hy,hz,hxy,hxz,hyz,h⟩
  · exact eq
  · have two := (hs _ hx _ hy _ hz hxy hxz hyz).1
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
    have ei := (single_iff a hx hy hz (mem_filter.mp hi).1).mpr (mem_filter.mp hi).2
    have ej := (single_iff a hx hy hz (mem_filter.mp hj).1).mpr (mem_filter.mp hj).2
    rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at ei ej
    exact (ne (ei.symm.trans ej)).elim
end OI

/- SPDX-License-Identifier: Apache-2.0
   Two positive signals are encoded as words of 32 bits per point.
   Their midpoint bisects the four distinguished rows. Their difference
   annihilates every other surviving row. All checks are integral.
   The incidence decoder uses the byte layout of OE06. -/

namespace OI
open Finset
namespace CProof

def first : ℕ := 0x4f2871004603b1004a7b23005a4ad20052d7d7004f67d9004973af0046dc9f005da889003e90b600375e120013d4550060b56a0030a40200398d9d0082af0f004fa6c5004c9d660040b51000475976005f3fc8004821820049e5fe0032e9a7002df48a006a1ef20068ff92003c142f006b151000550472006461c9005d072c0046fd5d00651167003302150063eb66005c3f200041b0e60041e41600489ee300248f60004a79a6008827630051161f2cf5834b006b57b600397c38005d6b02005cf5c7006392370054a24200649da6004cd347005180950053da36004923e1004c93df003ef48c003b464e005b46a800551f19003cbbf0004c54f300626e1b004f5e52003fbc9800194ca90041b0e60032fc260036ea51005215ba0052880900691211003e532f005d6b0200776c58005fe7890046f74600649da6002660a4003799ef00535cd50068f9a3003f05f1008827630054fe5b004ae59900381052004cd3470055f807005b46a8006e072e0031dcc6004923e100518212006b57b60030e6a800551f190038698100194ca900518095004c54f30032fc26005a17a200626e1b004c93df50b6be06003cbbf0003f05f1004f5e520036ea510068f9a30070d26e007227970046f746003d3010006e072e00381052008ce3d000691211006a83280054a2420053da3600436d4d003da25f0031dcc6002ebb19005b0eb60036a2da0030e6a8003799ef003e532f005fe789007c99b400535cd5005a0fe10047753b005a17a2003ef48c0054fe5b004f60da005bef08003fbc980018d59a00386981004ae599007d2bb9008cbfd300355a260052f7b5002099a50066ae530000000100776c580050782a00555c9a00817c8d007f341d0005c7742663ab55002d3d9d00421945005182120091d1ce24b4056b00312387000cdcd00033cd4f00627f80006b961b001ec098
def second : ℕ := 0x4c0b3b00552ffb0050b8890040e8da00485bd5004bcbd30051bffd0054570d003d8b23005ca2f60063d59a00875f57003a7e42006a8faa0061a60f0018849d004b8ce7004e9646005a7e9c0053da36003bf3e40053122a00514dae00684a05006d3f22003114ba0032341a005f1f7d00301e9c00462f3a0036d1e3003e2c800054364f003622450068319700374846003ef48c005982c600594f96005294c90076a44c0050ba0600130c49004a1d8d2cc45c25002fdbf60061b774003dc8aa003e3de50037a1750046916a00369606004e60650049b3170047597600520fcb004e9fcd005c3f20005fed5e003fed0400461493005e77bc004edeb90038c591004bd55a005b77140081e703005982c6006837860064495b00491df20048aba30032219b005ce07d003dc8aa0023c754003b4c2300543c66003696060074d308006399bd0047d6d700323a09005c2dbb00130c490046355100504e130063235a004e606500453ba5003fed04002d2c7e006956e600520fcb0049b19a002fdbf6006a4d04004614930062ca2b0081e7030049b317004edeb90068378600411c0a0038c591004e9fcd508cf2b2005e77bc005c2dbb004bd55a0064495b00323a09002a613e00290c1500543c66005e039c002d2c7e0063235a000e4fdc0032219b0030b0840046916a004759760057c65f005d914d006956e6006c7893004024f6006490d2006a4d04006399bd005ce07d003b4c23001e99f80047d6d7004123cb0053be7100411c0a005c3f2000463551004bd2d2003f44a4005b771400825e120062ca2b00504e13001e07f3000e73d90065d98600483bf7007a9a0700348559009b33ab0023c754004abb820045d7120019b71f001bff8f00956c38269af6ff006df60f00591a670049b19a000961de25429a8d006a1025008e56dc0067665d0038b42c002f9d91007c7314
def weight (a x : ℕ) : ℕ := (a >>> (32*x)) % 4294967296
def byteAt (x k : ℕ) : ℕ := (tape / 2^(8*(6*x+k))) % 256
def col (x : ℕ) : ℕ :=
  (2 ^ byteAt x 0 ||| 2 ^ byteAt x 1 ||| 2 ^ byteAt x 2 |||
   2 ^ byteAt x 3 ||| 2 ^ byteAt x 4 ||| 2 ^ byteAt x 5) >>> 1

lemma inRow {x : ℕ} (hx : x ∈ D) (i : ℕ) :
    (col x).testBit i = true ↔ x ∈ row i := by
  rw [row, mem_filter, and_iff_right hx, show range 6 = {0,1,2,3,4,5} by decide]
  simp only [col, byteAt, Nat.testBit_shiftRight, Nat.add_comm 1 i, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, exists_mem_insert,
    mem_singleton, exists_eq_left, or_assoc]

def active (x i : ℕ) : Bool :=
  (col x).testBit i || ((x == 64) && decide (i ∈ lost))

lemma inTab {x : ℕ} (hx : x ∈ D) (i : ℕ) :
    active x i = true ↔ x ∈ tab 64 i := by
  by_cases hi : i ∈ lost
  · simp only [active, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      inRow hx, hi, and_true, tab, ite_true, mem_insert, or_comm]
  · simp [active, inRow hx, tab, hi]

def entry (a j x : ℕ) : ℤ :=
  if active x j then -(weight a x : ℤ) else (weight a x : ℤ)

def accumulated (a j : ℕ) (l : List ℕ) : ℤ :=
  l.foldr (fun x r => entry a j x + r) 0

lemma sum_entries (a j : ℕ) (l : List ℕ) (h : l.Nodup) :
    (accumulated a j l : ℝ) = ∑ x ∈ l.toFinset, (entry a j x : ℝ) := by
  induction l with
  | nil => simp [accumulated]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_insert (by simpa using hx)]
    change ((entry a j x + accumulated a j l : ℤ) : ℝ) = _
    rw [Int.cast_add, ih hl]

def reading (a j : ℕ) : ℤ := accumulated a j (List.range 171)
noncomputable def signal (a : ℕ) (x : ℕ) : ℝ := (weight a x : ℝ)

lemma bridge (a j : ℕ) :
    lin (tab 64 j) (signal a) = (reading a j : ℝ) := by
  rw [reading, sum_entries a j _ List.nodup_range, List.toFinset_range]
  change (∑ x ∈ D, if x ∈ tab 64 j then -signal a x else signal a x) = ∑ x ∈ D, (entry a j x : ℝ)
  apply sum_congr rfl
  intro x hx
  by_cases h : x ∈ tab 64 j
  · simp [signal, entry, inTab hx, h]
  · simp [signal, entry, inTab hx, h]

def flips : Finset ℕ := {1,10,20,30}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma positive : ∀ i ∈ D, 0 < weight first i ∧ 0 < weight second i := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma readings : ∀ j ∈ I.erase 0,
    (reading first j)^2 = (reading second j)^2 ∧
    (reading first j ≠ reading second j ↔ j ∈ flips) := by decide +kernel

end CProof
open CProof

theorem collision :
    ∃ w v : ℕ → ℝ, (∀ i ∈ D, 0 < w i ∧ 0 < v i) ∧ (∃ i ∈ D, w i ≠ v i) ∧
    (∀ j ∈ I.erase 0, (lin (tab 64 j) w)^2 = (lin (tab 64 j) v)^2) ∧
    ((I.erase 0).filter fun j => lin (tab 64 j) w ≠ lin (tab 64 j) v) = {1,10,20,30} := by
  refine ⟨signal first, signal second, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨Nat.cast_pos.mpr (positive i hi).1, Nat.cast_pos.mpr (positive i hi).2⟩
  · refine ⟨0, by decide, ?_⟩
    exact fun e => (by decide : weight first 0 ≠ weight second 0) (Nat.cast_injective (R := ℝ) e)
  · intro j hj
    rw [bridge, bridge, ← Int.cast_pow, ← Int.cast_pow, (readings j hj).1]
  · have hf : flips ⊆ I.erase 0 := by decide +kernel
    change _ = flips
    ext j
    rw [mem_filter, bridge, bridge, Ne, Int.cast_inj]
    constructor
    · rintro ⟨hj, he⟩
      exact (readings j hj).2.mp he
    · intro hj
      exact ⟨hf hj, (readings j (hf hj)).2.mpr hj⟩

end OI

/- SPDX-License-Identifier: Apache-2.0
Adapts the two-unknown elimination of goldbach-proofs Jd03.Rank and the
inverse certificate link of Jg13.Recover. Here the tape recovers the Jg13
table, and the second annihilator is chosen according to the erased row. -/
namespace OI
open Finset
namespace LinearTest

def code (x j : ℕ) := (tape / 2^(8*(6*x+j))) % 256

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma codes : ∀ x ∈ D,
    ((range 6).image (code x)).erase 0 = (JG13K.pts x).image Nat.succ := by
  decide +kernel

lemma match_row {x i : ℕ} (hx : x ∈ D) (hi : i ∈ I) :
    x ∈ row i ↔ x ∈ JG13K.r i := by
  have h : i.succ ∈ ((range 6).image (code x)).erase 0 ↔ i.succ ∈ (JG13K.pts x).image Nat.succ := by
    rw [codes x hx]
  rw [← JG13K.ptsOK x hx] at h
  have img (s : Finset ℕ) : i.succ ∈ s.image Nat.succ ↔ i ∈ s := by
    constructor
    · intro hi'
      obtain ⟨j, hj, hji⟩ := mem_image.mp hi'
      exact (Nat.succ.inj hji) ▸ hj
    · exact fun hi' => mem_image_of_mem _ hi'
  rw [row, mem_filter, and_iff_right hx]
  rw [mem_erase, and_iff_right i.succ_ne_zero, mem_image,
    img, mem_filter,
    and_iff_right (show i ∈ JG13K.I from hi)] at h
  exact h

set_option maxRecDepth 8192 in
lemma absent : ∀ i ∈ lost, 64 ∉ row i := by decide +kernel

lemma score (d : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    JG13K.sc d (JG13K.r i) = lin (tab 64 i) d + (if i ∈ lost then 2 * d 64 else 0) := by
  let a := if i ∈ lost then 2 * d 64 else 0
  calc
    _ = ∑ x ∈ D, ((if x ∈ tab 64 i then -d x else d x) + if x = 64 then a else 0) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [← match_row hx hi]
      by_cases h : x = 64
      · subst x
        by_cases hb : i ∈ lost
        · simp [absent i hb, a, hb, tab]
          ring
        · simp [a, hb, tab]
      · by_cases hb : i ∈ lost <;> simp [h, hb, tab]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left (by decide : 64 ∈ D)]
      rfl

open JG13K (adj denomAt)

lemma matrix (j : ℕ) (hj : j ∈ JG13K.I) (x : ℕ) (hx : x ∈ JG13K.D) :
    (∑ i ∈ JG13K.I, adj j i) - 2 * (∑ i ∈ JG13K.pts x, adj j i) =
      if j = x then denomAt j else 0 := by
  rw [JG13K.totalOK j hj]
  exact JG13K.colOK j hj ⟨x, mem_range.mp hx⟩

def coeff (j : ℕ) : ℤ := ∑ i ∈ lost, adj j i

def second (e : ℕ) := if 173 ≤ e then e else 172

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma minor : ∀ e ∈ I, adj 171 e * coeff (second e) ≠ adj (second e) e * coeff 171 := by
  decide +kernel

lemma relation (d : ℕ → ℝ) {e : ℕ} (he : e ∈ I)
    (h : ∀ i ∈ I.erase e, lin (tab 64 i) d = 0)
    {j : ℕ} (hj : j ∈ I) (hk : j ∉ D) :
    (adj j e : ℝ) * lin (tab 64 e) d + (coeff j : ℝ) * (2 * d 64) = 0 := by
  have hb : lost ⊆ I := by decide
  have term (i : ℕ) (hi : i ∈ I) :
      (adj j i : ℝ) * JG13K.sc d (JG13K.r i) =
        (if i = e then (adj j e : ℝ) * lin (tab 64 e) d else 0) +
        (if i ∈ lost then (adj j i : ℝ) * (2 * d 64) else 0) := by
    rw [score d hi, mul_add, mul_ite, mul_zero]
    by_cases eq : i = e
    · simp [eq]
    · simp [eq, h i (mem_erase.mpr ⟨eq, hi⟩)]
  have ha := JG13K.expand_sum adj JG13K.ptsOK matrix d j hj
  rw [ite_eq_right (show j ∉ JG13K.D from hk)] at ha
  change (∑ i ∈ I, (adj j i : ℝ) * JG13K.sc d (JG13K.r i)) = 0 at ha
  rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq', ite_eq_left he, sum_ite_mem,
    inter_eq_right.mpr hb, ← sum_mul] at ha
  simpa only [coeff, Int.cast_sum] using ha

end LinearTest

open LinearTest
open JG13K (adj denomAt)

theorem rank : ∀ e ∈ I, ∀ d : ℕ → ℝ, (∀ i ∈ I.erase e, lin (tab 64 i) d = 0) →
    ∀ x ∈ D, d x = 0 := by
  intro e he d h
  have hm : second e ∈ I ∧ second e ∉ D := by
    simp only [second, I, D, mem_range] at he ⊢
    split <;> omega
  have a := relation d he h (j := 171) (by decide) (by decide)
  have b := relation d he h hm.1 hm.2
  have det : (adj 171 e : ℝ) * coeff (second e) - (adj (second e) e : ℝ) * coeff 171 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast minor e he
  have erased : lin (tab 64 e) d = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left det
    linear_combination (coeff (second e) : ℝ) * a - (coeff 171 : ℝ) * b
  have delta : 2 * d 64 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left det
    linear_combination (adj 171 e : ℝ) * b - (adj (second e) e : ℝ) * a
  have all (i : ℕ) (hi : i ∈ I) : JG13K.sc d (JG13K.r i) = 0 := by
    have hv : lin (tab 64 i) d = 0 :=
      if eq : i = e then eq.symm ▸ erased else h i (mem_erase.mpr ⟨eq, hi⟩)
    rw [score d hi, hv, delta, ite_self, add_zero]
  intro x hx
  have xi : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
  have f := JG13K.expand_sum adj JG13K.ptsOK matrix d x xi
  rw [ite_eq_left (show x ∈ JG13K.D from hx),
    sum_eq_zero (fun i hi => by rw [all i hi, mul_zero])] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (by exact_mod_cast (JG13K.denomPos x hx).ne')

end OI

/- Each row is lifted to a bit matrix indexed by the two endpoints of an edge.
   Track both the intersection and the intersection with at most one omission.
   A surviving edge must be the original edge, in either orientation. -/

namespace OI.PairCheck
open Finset

def rows : List ℕ := [
  0x200000000400041010001840a412a9b0360280a400,
  0x20a040004080800202008004000840034951,
  0x400880804012004a81021504ec10020120a,
  0x6000001000000086000424c020100ad5c00a4,
  0x838100004100808200000000000000000000000000,
  0x2410100084000020000100100000000000010000000,
  0x414225040022040200a000014000000000000000000,
  0x81409821800000864420000080000000000000000,
  0x10048a0110016310100058001010000000000000000,
  0x2009502a0438021023d810440400104a0,
  0x40000800100208100040000610030110c2204480e,
  0x200000000007040084500040408020e200000e89211,
  0x3000002200a100310000040c8a119122140,
  0xb80080042001004000002000000000000000000000,
  0x5088000040000000000004002000000000080000000,
  0x2204c500408000000800088008000020000000000,
  0x401223201800080400200040140000001200000000,
  0x4c10088086001010081800804000000004000000,
  0x1400000202900602a422058088000001e00680408,
  0x1000000008024202008000840006005a005094c822,
  0x1000140000000091c54298001554014802024010040,
  0x401140b48100145902800000040089003291,
  0x20043011c0900000000000002208a1010002000004,
  0x802081080000000080000000000002000100000000,
  0x6061004000604000001000600000040008000020100,
  0x408a0aa20000000000000020003108204000000000,
  0x800000002000000000000000000000000000000000,
  0x800000000000000080000000000000000000000000,
  0x20000000008000000000000000000000000000000,
  0x20000000000000001000000000000000000000000,
  0x2000000000040000000000000010000000000000000,
  0x2000000000000000000000200000000000000000000,
  0x400000000000080000000000000000000000000000,
  0x400000000000000000000020000000000000000000,
  0x200000000000400000000000000000000000000,
  0x200000000000000000000002000000000000000,
  0x10000000000010000000000000000000000000,
  0x10000000000000000000010080000000000000,
  0x80000000000004000000000000000000000000000,
  0x80000000000000000000002000000000000000000,
  0x400000000001000000000000000000000000000,
  0x400000000000000000000200000000000000000,
  0x80000001000000000000000000000000000000,
  0x80000000000000000000000002000000000000,
  0x200000000000040000000000000000000000000000,
  0x200000000000000000000000020000000000000000,
  0x100000000000000008000000000000000000000000,
  0x100000000000000000000000010000400000000000,
  0x4000000000000400000000000000000000000000000,
  0x4000000000000000000000400000000000000000000,
  0x1000000000000200000000000000000000000000000,
  0x1000000000000000000000000400000000000000000,
  0x8000000000004000000000000000000000000,
  0x8000000000000000000000008000000000000,
  0x100000000000040000000000000000000000,
  0x100000000000000000000000010000000000,
  0x20000000100000000000000000000000000000,
  0x20000000000000000000000001000000000000,
  0x80000020000000000000000000000000000,
  0x80000000000000000000000000100000000,
  0x4000000200000000000000000000000000,
  0x4000000000000000000000000010000000,
  0x2000000020000000000000000000000000000000,
  0x2000000000000000000008000000000000000000,
  0x1000000000040000000000000000000000000,
  0x1000000000000000000100000000000000000,
  0x1000000000000800000000000000000000000000,
  0x1000000000000000000000040000000000000000,
  0x4000000008000000000000000000000,
  0x4000000000000004000000000000000,
  0x8000000100000000000000000000000000000000,
  0x8000000000000000004000000000000000000000,
  0x800000000000100000000000000000000000000,
  0x800000000000000000000800000000000000000,
  0x400000000800000000000000000000000,
  0x400000000000000000000000000020000,
  0x200000000000200000000000000000000000,
  0x200000000000000000000100000000000000,
  0x8000000000000800000000000000000000,
  0x8000000000000000000020000000000000,
  0x40000000000002000000000000000000000,
  0x40000000000000000000000000080000000,
  0x80000000001000000000000000000000,
  0x80000000000000000000000002000000,
  0x4000000000000000080000000000000000000,
  0x4000000000000000000000040000000000000,
  0x2000000000000000040000000000000000000,
  0x2000000000000000000000000200000000000,
  0x200000000000010000000000000000000,
  0x200000000000000000000000000000100,
  0x40000000000000002000000000000000000000000,
  0x40000000000000000000000000000008000000000,
  0x800000000000400000000000000000000000,
  0x800000000000000000000000004000000000,
  0x10000000000000010000000000000000,
  0x10000000000000000000000000000004,
  0x20000000020000000000000000000000000,
  0x20000000000000000001000000000000000,
  0x10000000000010000000000000000000000,
  0x10000000000000000000800000000000000,
  0x10000000000800000000000000000000000000000,
  0x10000000000000000100000000000000000000000,
  0x4000000000010000000000000000000000000000,
  0x4000000000000000080000010000000000000000,
  0x800000000020000000000000000000000,
  0x800000000000000000000001000000000,
  0x2000000000001000000000000000000,
  0x2000000000000000000000004000000,
  0x100000000008000000000000000000000000000,
  0x100000000000000000100000000000000000000,
  0x40000000002000000000000000000000000000,
  0x40000000000000000000008000000000000000,
  0x400000000000000004000000000000000000,
  0x400000000000000000000000020000000000,
  0x1000000000000000080000000000000000,
  0x1000000000000000000000000200000000,
  0x800001800400800000,
  0x1000000020203000000000,
  0x10000000201000000200008000,
  0x1000000040000088100000002000,
  0x800040200000002000400,
  0x18000000040020001,
  0x2000000000000002000004000000000900,
  0x800200000000000800010010,
  0x40004080000000000000000000004040,
  0x400000080000100008000000200,
  0x100040024000200000,
  0x28000010400000001000,
  0x8000000200400000000040100000002,
  0x80001000000002000080000000008,
  0x2000400402000008000000,
  0x80000000000000001000024,
  0x1000000004000004800000000040000,
  0x200000000a0180000,
  0x10004400080,
  0x200008000000100000000000480,
  0x810000000000000001004000000020,
  0x40080020001002800000000000000,
  0x100020000020000480000000010000,
  0x410000021000040040000000,
  0x40000000020000020000002,
  0x100000000400000000002004000,
  0x100000000000000010000110000000008,
  0x8000000000000000000400000804,
  0x200000000000200010000800040000,
  0x1000004080004200000000000,
  0x400800000000000008000000081000,
  0x4000000000002000000208001,
  0x40000000000000000000c00200,
  0x20000000000400000200000000000010,
  0x100000000000c00000000100,
  0x10000040000010002040,
  0x8000100000000000100120000,
  0x2000200000000082008000000,
  0x22000000000000000008001000000,
  0x2010088000000400000000,
  0x8004002000000000000000000080400,
  0x8020040000000000800200000,
  0x21000020000000000000000200000008,
  0x2000002000400008000000001000400000,
  0x800004000000000010000022,
  0x400000000080000000100000000000,
  0x80040840000,
  0x20000000000000000000010c000,
  0x20000000000000600020000000800,
  0x1000008000100004000020000000,
  0x400000000014000800000010000,
  0x10004000000040010000004000040,
  0x800280001000000002000000000,
  0x80050010000000000000000000000,
  0x108000101000000000000080000001,
  0x40200000000000800000040001000000,
  0x100040000000002000000000008000200,
  0x800000044900010000000000001000,
  0x100000000000000000000002090]
def rb (i : ℕ) := rows.getD i 0
def incident : List (List ℕ) := [
  [1, 11, 21, 121, 147, 170],
  [2, 10, 19, 128, 140, 160],
  [3, 10, 22, 95, 131, 143],
  [2, 10, 18, 129, 142, 158],
  [1, 11, 21, 123, 149, 174],
  [3, 9, 19, 131, 136, 160],
  [1, 12, 20, 124, 151, 167],
  [3, 9, 21, 134, 135, 174],
  [1, 12, 24, 89, 122, 150],
  [2, 11, 21, 125, 148, 172],
  [0, 9, 18, 120, 135, 156],
  [1, 10, 19, 122, 143, 164],
  [2, 11, 21, 127, 146, 173],
  [0, 12, 21, 119, 151, 174],
  [1, 10, 19, 124, 141, 163],
  [0, 11, 19, 118, 147, 163],
  [1, 9, 20, 123, 138, 166],
  [1, 12, 24, 75, 121, 152],
  [3, 10, 19, 132, 144, 162],
  [3, 11, 18, 133, 146, 156],
  [3, 12, 19, 133, 152, 163],
  [2, 11, 18, 126, 147, 157],
  [3, 11, 18, 134, 148, 159],
  [0, 11, 19, 116, 148, 162],
  [3, 12, 21, 131, 154, 171],
  [0, 10, 22, 83, 120, 141],
  [3, 17, 20, 107, 134, 167],
  [3, 12, 21, 130, 153, 172],
  [5, 12, 19, 61, 151, 160],
  [3, 10, 20, 133, 140, 165],
  [1, 9, 19, 121, 139, 162],
  [3, 14, 21, 81, 133, 170],
  [2, 12, 23, 59, 128, 152],
  [0, 16, 18, 115, 118, 158],
  [0, 10, 18, 116, 143, 155],
  [1, 10, 18, 123, 144, 157],
  [0, 16, 18, 105, 117, 159],
  [0, 12, 20, 117, 153, 168],
  [2, 9, 25, 93, 126, 136],
  [2, 12, 24, 91, 125, 154],
  [3, 10, 22, 55, 134, 142],
  [2, 15, 19, 113, 126, 164],
  [2, 9, 21, 128, 139, 171],
  [2, 12, 19, 129, 153, 162],
  [0, 10, 19, 119, 142, 161],
  [0, 11, 25, 87, 117, 145],
  [2, 12, 19, 47, 127, 150],
  [0, 12, 20, 116, 150, 166],
  [0, 9, 22, 57, 116, 136],
  [3, 11, 23, 43, 130, 147],
  [1, 11, 20, 122, 145, 165],
  [0, 11, 25, 53, 119, 146],
  [2, 10, 20, 127, 144, 167],
  [0, 10, 22, 79, 117, 140],
  [2, 12, 24, 85, 126, 151],
  [0, 9, 22, 37, 119, 138],
  [2, 9, 25, 77, 125, 135],
  [0, 11, 19, 120, 149, 164],
  [3, 9, 19, 130, 138, 164],
  [3, 9, 22, 99, 132, 137],
  [0, 9, 25, 97, 118, 139],
  [2, 9, 25, 35, 129, 137],
  [3, 17, 20, 69, 132, 166],
  [1, 15, 18, 111, 121, 155],
  [8, 10, 20, 30, 37, 47, 94, 103, 121, 142, 166, 173],
  [3, 9, 22, 45, 133, 139],
  [0, 16, 20, 67, 120, 167],
  [7, 11, 18, 114, 145, 155],
  [2, 16, 20, 65, 126, 165],
  [0, 10, 22, 41, 118, 144],
  [3, 10, 20, 51, 130, 141],
  [0, 17, 21, 73, 116, 171],
  [8, 9, 20, 106, 137, 168],
  [1, 14, 21, 39, 122, 172],
  [6, 11, 19, 112, 145, 160],
  [2, 15, 18, 63, 127, 159],
  [6, 12, 18, 88, 151, 155],
  [2, 9, 25, 33, 127, 138],
  [0, 16, 18, 86, 119, 157],
  [2, 15, 19, 84, 125, 161],
  [5, 12, 21, 109, 152, 173],
  [1, 12, 24, 31, 123, 153],
  [2, 11, 24, 49, 128, 149],
  [0, 17, 21, 78, 120, 173],
  [0, 17, 21, 82, 117, 170],
  [3, 13, 18, 80, 130, 155],
  [3, 14, 21, 71, 132, 173],
  [8, 9, 20, 68, 135, 165],
  [8, 9, 20, 98, 139, 169],
  [7, 9, 18, 104, 137, 157],
  [8, 10, 21, 54, 140, 173],
  [3, 17, 20, 103, 131, 168],
  [5, 12, 21, 101, 150, 170],
  [2, 16, 20, 76, 128, 168],
  [7, 9, 18, 92, 139, 159],
  [1, 15, 19, 74, 123, 160],
  [2, 11, 24, 29, 129, 145],
  [6, 12, 18, 90, 153, 156],
  [7, 11, 20, 52, 147, 167],
  [6, 12, 18, 46, 152, 157],
  [0, 17, 20, 36, 118, 169],
  [7, 9, 18, 96, 138, 158],
  [7, 11, 20, 64, 148, 169],
  [1, 9, 23, 27, 124, 137],
  [8, 10, 21, 72, 141, 174],
  [4, 9, 19, 60, 135, 163],
  [2, 16, 20, 34, 125, 166],
  [7, 11, 20, 66, 146, 168],
  [0, 17, 20, 40, 119, 165],
  [6, 12, 18, 110, 154, 159],
  [1, 13, 18, 38, 124, 156],
  [4, 10, 21, 108, 143, 170],
  [8, 9, 20, 102, 136, 167],
  [5, 12, 19, 58, 154, 164],
  [0, 9, 21, 44, 137, 172],
  [2, 16, 20, 32, 129, 169],
  [8, 9, 21, 56, 138, 170],
  [8, 10, 21, 50, 144, 171],
  [6, 11, 19, 48, 146, 161],
  [4, 9, 21, 100, 136, 173],
  [3, 13, 18, 42, 132, 158],
  [8, 17, 19, 106, 107],
  [8, 17, 24, 68, 69],
  [2, 15, 18, 28, 128, 156],
  [8, 11, 22, 94, 95],
  [6, 11, 18, 62, 149, 158],
  [1, 11, 21, 30, 124, 171],
  [2, 17, 22, 82, 83],
  [4, 10, 21, 70, 142, 172],
  [6, 9, 24, 88, 89],
  [0, 15, 24, 74, 75],
  [7, 16, 19, 104, 105],
  [7, 16, 21, 114, 115],
  [1, 13, 18, 26, 122, 159],
  [4, 5, 22, 60, 61],
  [1, 17, 22, 78, 79],
  [8, 12, 22, 98, 99],
  [7, 12, 25, 96, 97],
  [2, 13, 14, 80, 81],
  [5, 17, 23, 58, 59],
  [8, 15, 22, 54, 55],
  [1, 16, 25, 76, 77],
  [6, 15, 21, 112, 113],
  [7, 10, 25, 92, 93],
  [7, 16, 23, 64, 65],
  [3, 16, 25, 86, 87],
  [3, 15, 24, 84, 85],
  [7, 15, 25, 52, 53],
  [6, 17, 22, 36, 37],
  [8, 16, 22, 56, 57],
  [6, 15, 20, 110, 111],
  [8, 13, 23, 42, 43],
  [4, 5, 20, 108, 109],
  [6, 16, 25, 34, 35],
  [7, 17, 22, 40, 41],
  [8, 17, 25, 72, 73],
  [7, 16, 24, 66, 67],
  [6, 15, 23, 62, 63],
  [8, 17, 18, 102, 103],
  [4, 14, 25, 70, 71],
  [4, 5, 18, 100, 101],
  [4, 15, 24, 28, 29],
  [6, 10, 24, 90, 91],
  [7, 13, 14, 38, 39],
  [6, 13, 19, 46, 47],
  [0, 13, 22, 44, 45],
  [5, 16, 25, 32, 33],
  [4, 13, 23, 26, 27],
  [8, 14, 20, 50, 51],
  [5, 11, 24, 30, 31],
  [6, 14, 24, 48, 49]]
def links (x : ℕ) := incident.getD x []
def num (x y : ℕ) := 171*x + y
def world : ℕ := 2^171 - 1

def full : ℕ := 2^29241-1
def nets : List (List ℕ) := [
[10, 13, 15, 23, 25, 33, 34, 36, 37, 44, 45, 47, 48, 51, 53, 55, 57, 60, 66, 69, 71, 78, 83, 84, 100, 108, 114, 130, 165],
[0, 4, 6, 8, 11, 14, 16, 17, 30, 35, 50, 63, 73, 81, 95, 103, 110, 126, 133, 135, 141],
[1, 3, 9, 12, 21, 32, 38, 39, 41, 42, 43, 46, 52, 54, 56, 61, 68, 75, 77, 79, 82, 93, 96, 106, 115, 123, 127, 138],
[2, 5, 7, 18, 19, 20, 22, 24, 26, 27, 29, 31, 40, 49, 58, 59, 62, 65, 70, 85, 86, 91, 120, 145, 146],
[105, 111, 119, 128, 134, 152, 159, 160, 161, 167],
[28, 80, 92, 113, 134, 139, 152, 160, 166, 169],
[74, 76, 97, 99, 109, 118, 125, 129, 142, 148, 150, 153, 157, 162, 164, 170],
[67, 89, 94, 98, 101, 102, 107, 131, 132, 137, 143, 144, 147, 154, 156, 163],
[64, 72, 87, 88, 90, 104, 112, 116, 117, 121, 122, 124, 136, 140, 149, 151, 155, 158, 168],
[5, 7, 10, 16, 30, 38, 42, 48, 55, 56, 58, 59, 60, 61, 65, 72, 77, 87, 88, 89, 94, 101, 103, 105, 112, 114, 116, 119, 129],
[1, 2, 3, 11, 14, 18, 25, 29, 34, 35, 40, 44, 52, 53, 64, 69, 70, 90, 104, 111, 117, 128, 143, 162],
[0, 4, 9, 12, 15, 19, 21, 22, 23, 45, 49, 50, 51, 57, 67, 74, 82, 96, 98, 102, 107, 118, 124, 125, 126, 169],
[6, 8, 13, 17, 20, 24, 27, 28, 32, 37, 39, 43, 46, 47, 54, 76, 80, 81, 92, 97, 99, 109, 113, 136, 137],
[85, 110, 120, 133, 138, 151, 163, 164, 165, 167],
[31, 73, 86, 138, 159, 163, 168, 170],
[41, 63, 75, 79, 95, 123, 130, 140, 142, 146, 147, 150, 157, 161],
[33, 36, 66, 68, 78, 93, 106, 115, 131, 132, 141, 144, 145, 149, 153, 156, 166],
[26, 62, 71, 83, 84, 91, 100, 108, 121, 122, 127, 135, 139, 148, 154, 155, 158],
[3, 10, 19, 21, 22, 33, 34, 35, 36, 63, 67, 75, 76, 78, 85, 89, 94, 97, 99, 101, 109, 110, 120, 123, 125, 133, 158, 160],
[1, 5, 11, 14, 15, 18, 20, 23, 28, 30, 41, 43, 44, 46, 57, 58, 74, 79, 95, 105, 113, 118, 121, 131, 164],
[6, 16, 26, 29, 37, 47, 50, 52, 62, 64, 66, 68, 70, 72, 87, 88, 91, 93, 98, 100, 102, 106, 107, 108, 112, 115, 150, 152, 168],
[0, 4, 7, 9, 12, 13, 24, 27, 31, 42, 71, 73, 80, 83, 84, 86, 90, 92, 104, 111, 114, 116, 117, 119, 126, 128, 132, 142],
[2, 25, 40, 48, 53, 55, 59, 65, 69, 124, 127, 134, 135, 136, 140, 148, 149, 154, 165],
[32, 49, 103, 139, 144, 151, 157, 167],
[8, 17, 39, 54, 81, 82, 96, 122, 129, 130, 146, 156, 161, 162, 169, 170],
[38, 45, 51, 56, 60, 61, 77, 137, 141, 143, 145, 147, 153, 155, 159, 166],
[133, 167],
[103, 167],
[123, 161],
[96, 161],
[64, 126, 169],
[81, 169],
[115, 166],
[77, 166],
[106, 153],
[61, 153],
[100, 148],
[55, 64, 148],
[110, 163],
[73, 163],
[108, 154],
[69, 154],
[120, 151],
[49, 151],
[114, 165],
[65, 165],
[99, 164],
[46, 64, 164],
[118, 170],
[82, 170],
[117, 168],
[70, 168],
[98, 147],
[51, 147],
[90, 140],
[40, 140],
[116, 149],
[48, 149],
[113, 139],
[32, 139],
[105, 134],
[28, 134],
[125, 157],
[75, 157],
[102, 144],
[68, 144],
[107, 156],
[66, 156],
[87, 122],
[62, 122],
[128, 159],
[86, 159],
[104, 155],
[71, 155],
[95, 130],
[17, 130],
[93, 141],
[56, 141],
[83, 135],
[53, 135],
[85, 138],
[31, 138],
[84, 127],
[25, 127],
[79, 146],
[54, 146],
[78, 145],
[45, 145],
[76, 129],
[8, 129],
[97, 162],
[39, 162],
[94, 143],
[38, 143],
[64, 124],
[2, 124],
[101, 137],
[60, 137],
[88, 136],
[59, 136],
[119, 160],
[92, 160],
[112, 158],
[64, 91, 158],
[89, 131],
[36, 131],
[72, 121],
[26, 121],
[111, 152],
[80, 152],
[109, 150],
[63, 150],
[74, 142],
[41, 142],
[67, 132],
[33, 132],
[23, 34, 47, 48, 71],
[36, 37, 45, 53, 84],
[15, 33, 60, 69, 100],
[13, 44, 51, 55, 78, 108],
[10, 25, 57, 66, 83],
[0, 17, 30, 63, 64],
[8, 11, 50, 73, 133],
[4, 16, 35, 81, 95],
[6, 14, 103, 110, 126],
[9, 39, 56, 79, 106],
[21, 38, 41, 54, 68],
[12, 46, 52, 75, 77],
[1, 32, 42, 82, 93, 123],
[3, 43, 61, 96, 115],
[27, 49, 58, 70, 85],
[2, 5, 24, 91],
[18, 59, 62, 86, 120],
[19, 20, 29, 31, 65],
[7, 22, 26, 40],
[7, 10, 56, 87, 105],
[5, 38, 48, 112, 119],
[59, 61, 72, 89, 103, 114],
[16, 55, 58, 77, 101, 116],
[30, 42, 60, 65, 88, 94],
[1, 29, 53, 90],
[14, 25, 70, 104],
[3, 40, 44, 64, 128],
[2, 11, 34, 111],
[18, 35, 52, 69, 117],
[45, 50, 67, 74, 96],
[12, 19, 51, 107, 118],
[0, 15, 21, 49, 98],
[9, 22, 23, 102],
[4, 57, 82, 125],
[8, 46, 47, 92],
[6, 13, 28, 54, 76],
[17, 20, 32, 80, 99],
[27, 37, 43, 81, 97],
[24, 39, 109, 113],
[34, 63, 67, 76, 85],
[10, 19, 97, 110, 123],
[21, 35, 78, 89, 99],
[3, 33, 101, 120, 125],
[22, 36, 75, 94, 109, 133],
[1, 5, 28, 74, 95],
[44, 79, 118],
[18, 23, 30, 43],
[14, 15, 20, 105],
[11, 41, 57, 58, 113],
[29, 50, 68, 87, 108],
[16, 47, 62, 64, 106],
[6, 26, 52, 66, 98, 112],
[37, 72, 91, 93, 107],
[88, 100, 102, 115],
[0, 31, 84, 92, 111, 116],
[24, 42, 71, 117, 126],
[9, 27, 73, 114, 128],
[12, 64, 80, 83, 86, 90, 119],
[4, 7, 13, 104]]
def net (i : ℕ) := nets.getD i []
def banner : ℕ := 0x40000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000001
def horizontal (m : List ℕ) := m.foldr (fun n a => a ||| (world <<< (171*n))) 0
def vertical (m : List ℕ) := m.foldr (fun n a => a ||| (banner <<< n)) 0
def mat (i : ℕ) := horizontal (net i) ^^^ vertical (net i)
def scan (x y : ℕ) : List ℕ → ℕ × ℕ
  | [] => (full, full)
  | i :: is =>
    let a := scan x y is
    if (rb i).testBit x ^^ (rb i).testBit y then
      let v := mat i
      (a.1 &&& v, (a.2 &&& v) ||| a.1)
    else a

def chosen (x y : ℕ) := links x ++ (links y).filter (fun i => !(rb i).testBit x)
def ok (x y : ℕ) : Bool :=
  (scan x y (chosen x y)).2 == (2^num x y ||| 2^num y x)

def check (x : ℕ) : Bool := (List.range x).all (ok x)



end OI.PairCheck

namespace OI.PairCheck
open Finset

def memberData (i x : ℕ) : Prop :=
  (x = 64 ∧ i ∈ lost) ∨ ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1

instance decMember (i x : ℕ) : Decidable (memberData i x) := by
  unfold memberData
  infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma bitTable : ∀ i ∈ I, ∀ x ∈ D, (rb i).testBit x = decide (memberData i x) := by
  decide +kernel

lemma side {i x : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    (rb i).testBit x = true ↔ x ∈ tab 64 i := by
  rw [bitTable i hi x hx, decide_eq_true_eq]
  by_cases he : i ∈ lost <;> simp [memberData, tab, he, row, hx]

lemma exclusive {i x y : ℕ} (hi : i ∈ I) (hx : x ∈ D) (hy : y ∈ D) :
    ((rb i).testBit x ^^ (rb i).testBit y) = true ↔ sep (tab 64 i) x y := by
  rw [sep, ← side hi hx, ← side hi hy]
  cases (rb i).testBit x <;> cases (rb i).testBit y <;> decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
lemma links_ok : ∀ x ∈ D, (links x).Nodup ∧ ∀ i ∈ links x, i ∈ I ∧ (rb i).testBit x = true := by
  decide +kernel


set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma net_ok : ∀ i ∈ I, (∀ x ∈ net i, x < 171) ∧
    ∀ x ∈ D, (rb i).testBit x = decide (x ∈ net i) := by
  decide +kernel

lemma encode_banner : banner =
  (List.range 171).foldr (fun z r => r ||| 2^(171*z)) 0 := by decide +kernel

end OI.PairCheck

namespace OI.PairCheck
open Finset

lemma chosen_ok {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (chosen x y).Nodup ∧ ∀ i ∈ chosen x y, i ∈ I := by
  obtain ⟨nx, ax⟩ := links_ok x hx
  obtain ⟨ny, ay⟩ := links_ok y hy
  unfold chosen
  constructor
  · refine List.nodup_append.mpr ⟨nx, ny.filter _, ?_⟩
    intro i ha j hb he
    subst j
    have h := (List.mem_filter.mp hb).2
    simp [(ax i ha).2] at h
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (ax _ hi).1
    · exact (ay _ (List.mem_filter.mp hi).1).1


lemma foldbit (p : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    (l.foldr (fun i a => a ||| f i) 0).testBit p = true ↔
      ∃ i ∈ l, (f i).testBit p = true := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, or_comm]
    simp only [List.mem_cons]
    constructor
    · rintro (hi|⟨j,hj,a⟩)
      · exact ⟨i, Or.inl rfl, hi⟩
      · exact ⟨j, Or.inr hj, a⟩
    · rintro ⟨j,rfl|hj,a⟩
      · exact Or.inl a
      · exact Or.inr ⟨j,hj,a⟩

lemma horizontal_bit {x y : ℕ} (hy : y < 171) (l : List ℕ) :
    (horizontal l).testBit (num x y) = true ↔ x ∈ l := by
  unfold horizontal
  rw [foldbit _ (fun i => world <<< (171*i))]
  simp only [world, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, num]
  constructor
  · rintro ⟨i, hi, lo, up⟩
    rwa [show x = i by omega]
  · intro h
    exact ⟨x, h, by omega, by omega⟩

lemma vertical_bit {x y : ℕ} (hx : x < 171) (hy : y < 171)
    (l : List ℕ) (hl : ∀ i ∈ l, i < 171) :
    (vertical l).testBit (num x y) = true ↔ y ∈ l := by
  unfold vertical
  rw [foldbit _ (fun i => banner <<< i)]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, num]
  constructor
  · rintro ⟨i, hi, lo, up⟩
    rw [encode_banner, foldbit _ (fun j => 2^(171*j))] at up
    obtain ⟨j, _, hj⟩ := up
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    have := hl i hi
    rwa [show y = i by omega]
  · intro h
    refine ⟨y,h,by omega,?_⟩
    rw [encode_banner, foldbit _ (fun j => 2^(171*j))]
    exact ⟨x,List.mem_range.mpr hx, by rw [Nat.testBit_two_pow, decide_eq_true_eq]; omega⟩

lemma mat_bit {i z t : ℕ} (hi : i ∈ I) (hz : z ∈ D) (ht : t ∈ D) :
    (mat i).testBit (num z t) = true ↔ sep (tab 64 i) z t := by
  obtain ⟨sub, val⟩ := net_ok i hi
  have h : (horizontal (net i)).testBit (num z t) = (rb i).testBit z := by
    rw [val z hz, Bool.eq_iff_iff, horizontal_bit (mem_range.mp ht), decide_eq_true_eq]
  have v : (vertical (net i)).testBit (num z t) = (rb i).testBit t := by
    rw [val t ht, Bool.eq_iff_iff, vertical_bit (mem_range.mp hz) (mem_range.mp ht) _ sub,
      decide_eq_true_eq]
  rw [mat, Nat.testBit_xor, h, v, exclusive hi hz ht]

lemma scan_ok {x y e p : ℕ} (hp : p < 29241) {l : List ℕ} (hn : l.Nodup)
    (h : ∀ i ∈ l, i ≠ e → ((rb i).testBit x ^^ (rb i).testBit y) = true →
      (mat i).testBit p = true) :
    (scan x y l).2.testBit p = true ∧
      (e ∉ l → (scan x y l).1.testBit p = true) := by
  induction l with
  | nil =>
    have hf : full.testBit p = true := by
      rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact hp
    exact ⟨hf, fun _ => hf⟩
  | cons i l ih =>
    obtain ⟨ni, nl⟩ := List.nodup_cons.mp hn
    obtain ⟨ha,hb⟩ := ih nl (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [scan]
    dsimp only
    split
    · next he =>
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · by_cases eq : i = e
        · exact Or.inr (hb (eq ▸ ni))
        · exact Or.inl ⟨ha, h i (List.mem_cons_self ..) eq he⟩
      · intro hne
        simp only [List.mem_cons, not_or] at hne
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨hb hne.2, h i (List.mem_cons_self ..) (Ne.symm hne.1) he⟩
    · exact ⟨ha, fun hne => hb (fun hm => hne (List.mem_cons_of_mem _ hm))⟩

lemma num_inj {x y z t : ℕ} (hy : y ∈ D) (ht : t ∈ D) (he : num x y = num z t) :
    x = z ∧ y = t := by
  have := mem_range.mp hy
  have := mem_range.mp ht
  unfold num at he
  omega

def Survive (x y z t : ℕ) := ∀ e : ℕ, ∃ i ∈ I, i ≠ e ∧
  sep (tab 64 i) x y ∧ ¬ sep (tab 64 i) z t

lemma ordered {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (hne : ¬ (x = z ∧ y = t)) (hne' : ¬ (y = z ∧ x = t))
    (cert : ok x y = true) : Survive x y z t := by
  intro e
  by_contra hn
  have hp : num z t < 29241 := by
    have := mem_range.mp hz
    have := mem_range.mp ht
    unfold num
    omega
  obtain ⟨hl, subset⟩ := chosen_ok hx hy
  have ha := (scan_ok (x := x) (y := y) (e := e) hp hl (by
    intro i hi ne cross
    have hI := subset _ hi
    exact (mat_bit hI hz ht).mpr (by
      by_contra hmis
      exact hn ⟨i,hI,ne,(exclusive hI hx hy).mp cross,hmis⟩))).1
  unfold ok at cert
  rw [beq_iff_eq.mp cert, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq] at ha
  rcases ha with h|h
  · exact hne (num_inj hy ht h)
  · exact hne' (num_inj hx ht h)

lemma symmetry {U : Finset ℕ} {x y : ℕ} (h : sep U y x) : sep U x y := by
  unfold sep at h ⊢
  tauto

lemma step {U : Finset ℕ} {x y z : ℕ} (h : sep U x y) (k : ¬ sep U y z) : sep U x z := by
  unfold sep at h k ⊢
  tauto

lemma both {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (hxy : x ≠ y) (hne : ¬ (x = z ∧ y = t)) (hne' : ¬ (y = z ∧ x = t))
    (cert : ∀ i ∈ D, check i = true) : Survive x y z t := by
  rcases lt_or_gt_of_ne hxy with h|h
  · intro e
    obtain ⟨i,hi,ni,sep',miss⟩ := ordered hy hx hz ht hne' hne
      (List.all_eq_true.mp (cert y hy) x (List.mem_range.mpr h)) e
    exact ⟨i,hi,ni,symmetry sep',miss⟩
  · exact ordered hx hy hz ht hne hne'
      (List.all_eq_true.mp (cert x hx) y (List.mem_range.mpr h))

/- The final deletion-to-cardinality step follows JD03.two in
   Conjectures.TriangleLogSaving.Jd03, goldbach-proofs (Apache-2.0).
   Here witnesses are row indices, not masks. -/
lemma two (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ e : ℕ, ∃ i ∈ I, i ≠ e ∧ P i) : 2 ≤ (I.filter P).card := by
  obtain ⟨i,hi,_,pi⟩ := h 175
  obtain ⟨j,hj,ne,pj⟩ := h i
  exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,pj⟩,i,mem_filter.mpr ⟨hi,pi⟩,ne⟩

lemma result (cert : ∀ i ∈ D, check i = true) : separation 64 := by
  classical
  unfold separation
  dsimp only
  intro x hx y hy z hz ne nx ny
  constructor
  · apply two
    intro e
    obtain ⟨i,hi,nie,xy,yz⟩ := both hx hy hy hz ne
      (fun h => ne h.1) (fun h => nx h.2) cert e
    exact ⟨i,hi,nie,xy,step xy yz⟩
  · intro t ht tx ty _
    exact two _ (both hx hy hz ht ne (fun h => nx h.1) (fun h => ny h.1) cert)

end OI.PairCheck

namespace OI.PairCheck
def batch (a b : ℕ) := (List.range b).all (fun i => check (a+i))

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk0 : batch 0 57 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk57 : batch 57 23 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk80 : batch 80 18 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk98 : batch 98 15 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk113 : batch 113 13 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk126 : batch 126 12 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk138 : batch 138 11 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk149 : batch 149 10 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk159 : batch 159 9 = true := by decide +kernel

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 20000 in
theorem chunk168 : batch 168 3 = true := by decide +kernel

lemma batch_use {a b i : ℕ} (h : batch a b = true) (lo : a ≤ i) (hi : i < a+b) : check i = true := by
  have hc := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using hc

theorem checks (i : ℕ) (hi : i < 171) : check i = true := by
  by_cases h0 : i < 57
  · exact batch_use chunk0 (by omega) (by omega)
  by_cases h57 : i < 80
  · exact batch_use chunk57 (by omega) (by omega)
  by_cases h80 : i < 98
  · exact batch_use chunk80 (by omega) (by omega)
  by_cases h98 : i < 113
  · exact batch_use chunk98 (by omega) (by omega)
  by_cases h113 : i < 126
  · exact batch_use chunk113 (by omega) (by omega)
  by_cases h126 : i < 138
  · exact batch_use chunk126 (by omega) (by omega)
  by_cases h138 : i < 149
  · exact batch_use chunk138 (by omega) (by omega)
  by_cases h149 : i < 159
  · exact batch_use chunk149 (by omega) (by omega)
  by_cases h159 : i < 168
  · exact batch_use chunk159 (by omega) (by omega)
  exact batch_use chunk168 (by omega) (by omega)

end OI.PairCheck

namespace OI
open Finset

theorem separate : separation 64 :=
  PairCheck.result (fun i hi => PairCheck.checks i (mem_range.mp hi))

end OI

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 16384 in
theorem Conjectures.TriangleLogSaving.Oi05 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lost : Finset ℕ := {30,37,47,103,121,173}
let keep := I \ lost
let B := keep.image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let laws := D.powerset.filter fun W =>
  Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let allowed := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tab := fun a i => if i ∈ lost then insert a (r i) else r i
let tests := fun (a : ℕ) =>
  let h := tab a
  (∀ i ∈ lost, a ∉ r i) ∧ (I.image h).card = 175 ∧ (∀ i ∈ I, allowed (h i)) ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (I.filter fun i => sep (h i) x y ∧ sep (h i) x z).card ∧
    ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
    2 ≤ (I.filter fun i => sep (h i) x y ∧ ¬ sep (h i) z t).card) ∧
  ∀ e ∈ I, ∀ d : ℕ → ℝ, (∀ i ∈ I.erase e, lin (h i) d = 0) → ∀ x ∈ D, d x = 0
(D.filter tests) = {64} ∧
  ∃ w v : ℕ → ℝ, (∀ i ∈ D, 0 < w i ∧ 0 < v i) ∧ (∃ i ∈ D, w i ≠ v i) ∧
  (∀ j ∈ I.erase 0, (lin (tab 64 j) w)^2 = (lin (tab 64 j) v)^2) ∧
  ((I.erase 0).filter fun j => lin (tab 64 j) w ≠ lin (tab 64 j) v) = {1,10,20,30}) := by
  intro D I tape r lost keep B lin laws allowed sep tab tests
  classical
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat :=
    Subsingleton.elim _ _
  have df : (fun i j : Finset ℕ => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have hr : r = OI.row := by
    funext i
    ext x
    unfold OI.row
    rw [@Finset.mem_filter, @Finset.mem_filter]
    rfl
  have hl : lost = OI.lost := by
    unfold lost
    rw [dn]
    <;> rfl
  have hk : keep = OI.keep := by
    unfold keep
    rw [hl,dn]
    <;> rfl
  have hb : B = OI.B := by
    unfold B
    rw [hk,hr,df]
    <;> rfl
  have hw : laws = OI.laws := by
    ext W
    unfold OI.laws
    rw [@Finset.mem_filter, @Finset.mem_filter, hb, dn]
    <;> rfl
  have ha : allowed = OI.allowed := by
    funext U
    unfold allowed
    rw [hw,dn]
    <;> rfl
  have ht : tab = OI.tab := by
    funext a i
    unfold tab OI.tab
    rw [hl,hr,dn]
    by_cases hi : i ∈ OI.lost <;> simp only [hi, ite_true, ite_false]
  have hs : sep = OI.sep := by rfl
  have hlin : lin = OI.lin := by
    funext U w
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp only [hi, ite_true, ite_false]
  let canon := fun (p : ℕ → Prop) (s : Finset ℕ) => s.filter p
  have normalize (p : ℕ → Prop) (d : DecidablePred p) (s : Finset ℕ) :
      @Finset.filter ℕ p d s = canon p s := by
    ext x
    unfold canon
    rw [@Finset.mem_filter, @Finset.mem_filter]
  have testing (a : ℕ) : tests a ↔ OI.passes a ∧ OI.separation a ∧
      ∀ e ∈ OI.I, ∀ d : ℕ → ℝ, (∀ i ∈ OI.I.erase e, OI.lin (OI.tab a i) d = 0) →
      ∀ x ∈ OI.D, d x = 0 := by
    dsimp only [tests]
    rw [ht, hl, hr, ha, hs, hlin, df, dn]
    simp only [OI.passes, OI.separation, and_assoc, I, D, OI.D, OI.I, normalize]
  constructor
  · apply Finset.ext
    intro a
    rw [@Finset.mem_filter, @Finset.mem_singleton, testing]
    constructor
    · exact fun h => OI.unique64 a h.1 h.2.1 h.2.2.1
    · rintro rfl
      exact ⟨by decide, OI.passes64, OI.separate, OI.rank⟩
  · rw [ht,hlin,dn]
    obtain ⟨w,v,hp,he,hm,hf⟩ := OI.collision
    refine ⟨w,v,hp,he,hm,?_⟩
    refine Eq.trans ?_ hf
    ext i
    rw [@Finset.mem_filter, @Finset.mem_filter]
    <;> rfl
