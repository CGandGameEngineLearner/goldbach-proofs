import Conjectures.TriangleLogSaving.Oe02.BridgeMap
import Conjectures.TriangleLogSaving.Oe02.Row

/-!
An assignment witnessing at most six missed rows.  The first two tables
encode mutually inverse permutations, one byte per point.  Each row of the
third table has a bit for each of the 166 allowed columns, followed by a bit
for complementation.  We compare all coordinates with the incidence table
and use minervaowl7's JG13 proof of the interpretation of the column masks.
-/
namespace OE
open Finset JG13KPrime

namespace Witness

private def forward : ℕ := 0x1201223a1f0513030b3f50095b16060a191b0408071129280c101d0e2d2533004515392b025c211a1c300d4d513220671424406d232f5f492631700f621e6c18364c177b343b3741542785712e35982a556147422c6e73383e5a60434a7e7c663d7f483c52937d4e4659696f756a56587765874f64448d8a90828b576394684ba0848c7983538f9ca899749a969d788e5ea36b805d88aa72769591a1a49b92a29f8997a77aa59ea681a986

private def backward : ℕ := 0x1401220703050e190b0f2a0a041d230d1f215c081e112d450c1032241b3428303309153800602926310217494d444c6706271c3a123e2054135f703f55776c183d402c7b4b39362e6e5950741a16859e51413b2f3c5a6225467ea037437f692b4e734858428a354f576378a1524a4765a78853646a5d668c7d7181755e8e56875b949361728d7976a8847ca66d908299839a6b689d897aa4aa95916f8f8092a29b9f97969ca598a386a98b

private def cuts : ℕ := 0x172b9d97831c1ac7c551c2a31d6c1012d2ebaac252400000000000000000000000000000000000000000345a934f7b220d7ece0f92563473032f1a173e02631bbe1cae5853a6f1620fbbc23b19af7c3629e0e823cc18d4ee24b3b546d65f2c128954e467f961b31baed2f155f1890ae26afbd50a1b2bced1e6ba3353f5a188dfedd9f9317c189a3064eb845b37db5251a8082a72090a47a36f3d9581f90257c2064c27d55a3bb10117312663da7e4dbd5d4482f565a54590eefc59409cffbd0bbc7b3c4bf3bd31ac3fe72877277081dfa46321233a460512095a34a7e0b4ac12bdbc1eba83646282357cdd766ca0bfab5a700a75452c9c11acd930e936b229bee9095650a4b2bc802bf809ae37eedbb4c4acb40435834c0f5f338276c2121c2e4aa0cbc7dedfd1f29b4888556b1eff2e58c6f11a46713d7cccfefe01283f8f5a5d11829562c0ecc7ed326a0c1cb49c63606dcc2f4861f2a6f98bf69da40c351723e23cc7a42c5e21194fc5572716b49f1d175a1e04deb1637076b9849e72aa848631a0087c3b1fdd9a8c20894c352fdf0fcf99b3e4b4e799a546affde5ca21321e3536ead3106bd0e203d94c4c18ecbad77e7a7d1bb92ca1ee8904f26fa5b2da584bd908f1cd253a06fe0ecb475fbbe6295f8eb98f0e238ffc1c6897fca7dfc02c2815f6349149cbda64cbf7acd42f6db765634bad7230cde1bc965236ef1e7bbdc979a4d73fe21c5f3f9e940fc7e7746382cf2321c02446e8d35b7186d05b25aa555f6a63a0b233e443673c5a6ba641cc0632bd07c48fe3ab4ed1909a8b5a6fb7438c6f3115ea6e2c5a0a16f923040c06e82d04a71c625fbfce4ff98e82f7f649ebb818cc4af5c233365d051458cfab207815a5d58c0a1c7f234660943c7c3bfd6a82dc316c000b460cc02947a548f072b0ef2291fd5e176140df5ea255d841cfaa0072c0de6e547b354b6cc1a7fbb8a6b809dc1e6e81ac610db050d676cae935208be230be1ea28f66a17004a6e8c9704b60db0f4c1b32405b955607c1637adf2e2eba5cadf4580ef9e880e0c39a8285150389bfc8d8552410dab89cb6bec4d5bcfb5a130fae8ae0a499fd4fdc9d86f0156c0889469ab9b6b17879041cdf0ad551d77a896aa300ca78de229e39ff61edb1c0e731866ad349f129ceb81090961127c6e43d0de14882ab777a8edd4f1e947a9699705044656278b8cb5e7f3f0765bf6f1106d0549f27288b1bdb30b768b30a70c42a5ae72d14012d2a236ab22687d330344faf081c7eb643e6af546dba5bbbc0d2d0c2305e1e865af1588e568c9b0e97c4dfe4bf0aa20c77658971f21860f20254b4e5c498892aa92cc12485974c3fa92c345ee870944da7bafc4f90ef1dc98c510aecef630baaa1b7c4f67e8ec4fafe6916f3edd4c9c8d818617241e27589649092c6749965507fbae5ef6e5af143a1cff4c7f3ce59cba723af2dfd75c3c862cdfd7eeb102b2d0b2bd9e1baafed70724b906d74c43c1b6c68a2662bdfeb86c474abd4a13a6ae4de27778df4ef0518ea134926502a3abbd2e4f4ba6f84ef81280000000000000000000000000000000000000000046af66d6cb40f3c17350a629e8d267cec95d8d0d6338ce11999c4fa05f3670d27d165c3dc41ef800120ad4d35150732c5caf347a9b761604ed44e8d2822f2300034861c06c4cba8c94006a994fad1782f7b7c6d08b232e07270e5411209884445812107c9c1d35f1546dd573c198100620e500f4436bf5a0ae890b8b170f49c5633650744225571923aeb8435f1b6bc33173ef1d9b23e9c14808cac81ac978ca3b1ea1705aa00b1cb53ce5fdf51488e53b18bd006c5051810f65b09fdd9dc2ac013af75f6972a45fbd08fe312968a1dfbecceb85da1bc0a21140a4b5856fadf2155f5a21d112858329d5e6df450abe788cd5f372f39937d0a07a38e608bb55fc2d4f221b52eb71c55c67eff73a035eb50ca6c45e16c6c1c0033910f2a3c0642e0b9393eb1a3ff007c2d13513bfd98b46cd249ef9c8a1367a2d5654383d211da2fd4da672dd754623076c9d8a8cf9f829ceb653b641755375b30913f434a1584024a7a0000000000000000000000000000000000000000000dad4c74c455e5d93c374cdc9e4c7d7db44de235b430616e13229b47fba1a0002f7723cca4a4d223e5e45cfd126dfc60e4cae35f4d82052b0e1bf65c646eb71320e889249cef7acea9e3737ace5205a52ca30a7be7450cf7a29ed0b84ceb55c050d99b03e5e1ba87a1346bd7cb8430b851ae82a0c81ff9b7fa83c8509d00b3bfa829bd2b4d1e12ae227470860143d4bb90075e62866643721aeaa2208d2e112c2cbd0657fb22444fc440ee83c94c6aac50798ad1ea5c418b9fb8793225777571e23aac44bf31e367416b7ab28625f428d3be90c84013fce4acb7d9e01ebb740ba97f2c63e6495358e28908ad0d807b53eafcd96d2c8e60250a1e1c4ede7c820b7b818e3700ade69474b62cd1fd460114983a3717580d5acdf8f4b61bbbb114caf4e3a9006a11e9583a66196ea0cb51c3938152379abd699072b3450bad8dfe40cecd764a98d5039558207de906abe2e2024acb76829c3d41fb000fcd5b7d3069326c9340eadd4fe558f7798a91d74175153ff4159fd415b4acaa6a444995eb0fed9a06f96d053f175437772011ade9dbe06dc94351e80573de823fef8ec242ad143c25e5215d0ba3c061345207aa426a118ea54cd8a332ce0166a206a898ee16f581716b40716e578776785269f4e59a27a71daf64213b6ba82cea215cc6ba6beb88579f6e1a391b8321ed223dc713535a97b629a621d253ebc2fa9f55c5c60927e3f52d15584303a38de6b716d2e2a3c5f6f350223d9747a126ced5d235a1dc9dca111c7cdd0764deb128487610b1091ba7196f3c67a046bff08fc93bc65664abaa0c482c4411301e5eb3609c1b00221f5151eeabdf7637f19a5ad16a83deeddd31779b9f348cca277a1d5e037d920ce4d58f79b574f82e4eacee9da3a7ae943f0ae40a948d4cdb1cac47b9609d8089fbe0505eb17fe27139ad47dd98723ddd395d9cb2f1fbc129b967cb656e93a1dec31decc79d6e4bae9604f8571f110c819fc513d2cc4397f69dd6f3931b34fb6cd3d99a9a5df7ad9b669999910685b37583441a658d3d9c92df8d95050bdaab374bcfa6f7a3b8050ae75af57b06f45b99cfcdf63d172fd923be02dc65b53d16805d6ce3b507ef18248a7335acaffa06d1583ae13ea8e58a433762df91dbda59815c10c5ac4275255120c133685cb69969eea68fb4d94c6b35afcb9c2d5894275eb064f99c9c9c79b146d2faa581d0079d01ec9e153b7643d68be417db50060213c89c35b920cb0cb7129c88bdd545c6f6dc4afadb7731f423c4fa21aef974f2394443cb9fdf1583e561e667b60dcf7ed07445827256a639ffc22e599e036188af8cbe2bdb8ebe523ada6c73955361b936b4d5eb7ebc85491f7a19436fc74d80000367adc8db28ccb923a4f949288f920158dce4e619c43c97f1d03884d93a90281cd5687a354112876eabeb8ea570089a9e29cf30762cc8de31f0e83d9923bd426b33bbb9016a80c2c1c0c8bca581c6639879bd3fa20467b32f4075539d6a9086de298221992324dc038dca7fa551a0e97b17f08d4cc74cee5d3563519c375c9752e0419a8f318bdd37ea3b6491761b49b63d8a745197a6f72d66692a549fe9004c4bb700a7d87aa8ae4a4d8fd000000000000000000000000000000000000000001df046124aab7ca1d79e71075ef9577fc2836917bcd8adf2bbb49fe75662565b5afbf0150dc99e2210c26fd3fd37e9c35a7d5cb1dc4d7b4459ea206b34f3af9c938a5805b65b9ed403af9fe4921bf2c180ed8e91b1d2b20f848bea88dd3306a33e1fbffcd01d5e1976615702a292fbcba35d45c70f24ec8f918734dc72e9fbeae378d310c9cda4481d5c320b266fc7eab07112e122be5cb27c0aa2c3cf01a651351a9d1fccc52dc79db548d7310281e9ac1388d4efa6971ca94c69d200000000000000000000000000000000000000000064f3252ddcde5608ccbdfb7a1acdc62e0912daf2de5c34d5148d41f61ed3513ad1501762ac7af1ca6946fc5517b178e02f5479b0ba6bc51453c31af408cc54c5ec0f4cec0497f7d65e2009288ccb59054b1991eb0b5d9db8f6ca2fa5126f94a027643ae977cab32e464da78a546c71e10584644f7caa6eafec13136678c0000000000000000000000000000000000000000009cec074a01ea12e8d1d0f0a2672a4ed264ebdf413ef7feb6926162c420d0d5ba62ac2b6a7e6593bdbe95cfcd0c3ab52accd77dfbac86a6a4d5b50909a863d9bdf0327f75f7fcbc4fa029f7282a147f6cbdedca4bd0d5e9d05c40dae37a40ce5a6dffab0711bbd8abc0fd7f30ebd0bb71d9b238376091d7b546379e1866303e72276be436e77ec346c0f5481a87a15694277e929f5444112114c273c9f6b55215a8a69830175a4f2693f6920dda9a33165bc66826ba4b07b94a5b51880719dd2a6dc9f95608b9858b47bb8fa4b0b754a22e364d84fb0beb58cdb4799af22f1eb8440b569954189dc4cf19e549aea50eec97c2744d974accab0506accc99547584dac7ad5feaf1ed9e0f018360b73e7bd246ac6e4111e5271ad0527f86322a4564f163b6b52567de6fa3ca497bf58a9e58095f1c93a36e8d89e4516fed043201cf6819f4a2392e9d1da6dc49c0593a2904a3ccff4800c924c2a3ff967e951ea34dd0c4f58bea4a4bf8baf40df620e2ca1869ffcf1cd12ac4bce69bd675765547c7a4b9d10b60cde56422293682585f85c0a4edd77e2a93d984d8e469500977cbc0e5df983f6d9bc93d0c5061339454eacfcdbb8c8a6c2c21a1e3f5efba3e3c50739a22c2e44b72f5a0cbc120acb52b1b1225070c903d4021a7bb56d5767d5be6d831a6bac5b86eabfd0b37f7cad57a65947db5ebda5e7fb12e82d99163fb75119a4cbbcc963db6715c2ec32107b78e2af22352ea10ea77fe8c994ad3e61ac3e1b4c0a4f1c9ee2c7d1058d46009bb5b1347873e5fca713e5726de0b9b0658a9c0518b452ae03cd3e76888983b637c283d5ba744e23d1f60d67c071001645ec677a521a6becdd71242d3533634d8e085f3431b9e

def perm (x : ℕ) : ℕ := (forward >>> (8*x)) % 256
private def back (x : ℕ) : ℕ := (backward >>> (8*x)) % 256
private def word (i : ℕ) : ℕ := (cuts >>> (167*i)) % (2^167)

private def unpack (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if m.testBit n then n :: unpack m n else unpack m n

def cols (i : ℕ) := unpack (word i) 166
def flip (i : ℕ) := (word i).testBit 166

private def skip (i : ℕ) : Bool :=
  i == 30 || i == 37 || i == 47 || i == 103 || i == 121 || i == 173

def holes : Finset ℕ := {30, 37, 47, 103, 121, 173}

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

theorem upper : ∃ f, bij f ∧ (miss f).card ≤ 6 := by
  classical
  refine ⟨Witness.assign, Witness.assign_bij, ?_⟩
  have h : miss Witness.assign ⊆ Witness.holes := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact Classical.byContradiction fun hn => he (Witness.realized (mem_range.mp hi) hn)
  exact (card_le_card h).trans (by decide)

end OE
