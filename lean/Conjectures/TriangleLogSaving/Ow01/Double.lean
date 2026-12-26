import Conjectures.TriangleLogSaving.Ow01.Frame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset

namespace OWDouble

def packed (r : ℕ) : ℕ :=
  if r = 0 then 0x40000000400000004000000037856a283ffffd443fffffd33ffffec03fffff7e3fffffb03fffffbc3fffffa83ffffd443ffffe344fff28dc405f33543ba80f3441702f64468a05242fc0fba445655e283ff3e338318c22603bb547f83bf49ca043bc0c2c3fc1975446d2b0144ba483c44459acfc45cedb644c9bcdbc3cc30c70484b7bcc486eb768499a52a04726fd204cec068847ea77784c9a3ce05662db0852f756b05ededd18519a8a0854e0a7b04cc73a10447394a835c223e83ad5f6c04272211037aea5f03e8335583fe6ede04572bfc840bfa1f83e54bed03d34eb102fb5a8d035571a303ce445705b9c6d8053bcc0d85481484052b2060852137f884815d1343c94ebc43a7dbe74344dbe783cac70502fcc31403e51d94034a29ee84e17429835b9cf183c7acc0837043db83610ccf03a809ce81a6b8df043bb82a0456a1bb6369b2378465e8cf041d99a303f7712683afb84d02e5148f050cf89a03961f078560674d833648eb04acd7d78492a94b041d1fd20410610704d0a35e03a77520049c4dd1839909ec83ed464c8510fc7904e1b8a883530daf05037fc204548804645cf95e041c41ea33e97b7083f0d99004723a170481e59f843f0d4a03a1f15e0382eb11e4770cdd83310aae840bdbfa049e00c1e39c1b5f8597fa648365503c04d285b602f86bc283c0a8ad830b1b9e02f79afd837a9e49834e9ae282e677580411a46a84b7e96d0508149982b7d89e043bfeb603778718843e16c902a9d9498485f03e032ff8498403abab04b888f503428d7c02c5ceec84ac5a23342c84608376d74fe36355b10361398133adcf2863e7367904e06368846f245583acd32604d20ef8842018a903a5271d82afb84e046284b3b2ceb06f128e8c3d13c0e56512f3cada134ec5df538393131308546fd2d1376bd3dfd835b2eb27e293f4c882943cfd6e9375721f63119e189275349d137acd7813bd8e38140fdfb7144161771436ee1814e2906a146fcbb114004520128cb561140a686ed4540ccf9 else
  if r = 181 then 0x40000000400000003fd81b303a58f1703ffffed43fffff6a3ffffe3e3fffff923fffff013fffff403fffff583fffff743fffff924a94c262404d445a3d3bd27240f0b31a4457450a354912fa4389430840062520366aaec83d21de803d50f508428c91d83ff17ee8448e7a2847dd3b604303f13843da5c0c4856086c3de688484569850c458b231046598c5044bb8ab0487a78c845263bf84851e5e84ec528884ca4bac8547838b04b99ea684de39be84868aaa842fd32f039306e403c830030419c76f03aa280b03f1dbba03ff1be5043aaefd0408fc9b03edc55e83e57fd4835576fa838f227e83df6bb7852596f204d0e81904daa80404c5d02304bfc4120456a06bc3dc050243c54c10c3855ef903dbe2420353df2583ecd982838747500495a3b70394eefc83ddcd5c83a0a39e0399be0a83c607a382719737842763d4043b147ea39b715f844464200415c00703f995ad03c8db5c0346408404b1577813b8335b04e8ce27837c081d0471cd629460a383041487f7840b76920488b73f83c6f52d8466a36903be304b83f4589284b498af8495e034038eced504ab07a894396d3e243f82458411b29ba3f1f5b313f57905044c466a8455a9f60429665483c31c4903ae1c4fa44d5ab7037851dc0409b61d0467efe723bce3ab050cb8bc039bb91f048c14ed8352da3a83d7289983607922034f798583a86c5f038c01be0343ba76040bc79f1478023f04aff6cd9326344c0429eaeb03a78ba0042a3c8c831d48e60459bf7d0377aa138403362b0476427813842b9e833082d5046ef8f0241e2cd493a666cba39bbcd0039596caa3cae50823f05440849512670448835983c8c93e8489502b0413296e03c7f5f483221e61043fddb5a333bf1b530a628fd3d3e542d34cd687438841be33abc1505358b04fd335a08e93e85213b346e7d053f48694d4244172d3a4272db36126db52f840d353a5fe9653d0d74ed409b79574278373d4213237f4954c2b54473727d3fda7815307a22d5404a887b435d3ecd else
  if r = 182 then 0x400000003f314710400000003f3147103ffffc7c3fffff2e3ffffed43ffffeb63fffffba3fffffe03fffff883ffffdd03ffffe5241f781123ff9a0023fd698d2404b468240c552923ddd0642407dfbe0400dc0503e3ed6b03f49d140400bb44040a5df00401f79b041021ea041c52ad040bf737040c36b1c4168864c3f99a6c040a2d35c40b93250413c77f040e86a70416959f04102c690419ed4404233e3c84219604843dcd83841f7842842a9de48418948f040cb9b203f1e09703fae38b0407523d03f317f50400906003fe7f64040bd8b20401199a03fe41570402689503e7ea5b03efe6de03fcc87704335a18042778ab042b29d8041ec7a10423f1ae040f48a303faf5fb03f50c2703f1e9f703f6e69b03dfc10503f9e17003edce3504201d3b03ec626604005edd03f2f2cf03f0544303fa736503bbe4d8040bd73b040e940c63e84a6404104e830407234e03f7dfb003fa34e003e19ead041c942ca3ecae1a04261baf03e82421040f4768a40a122f0403fc9603ffee3f04108bcd0401bdb9040aad3903feb24003f7cba60425e5d6041950f003e9401304139381a415ae09640e8e6304046c72e3ff2d56a3fb7616040991a1040fa2f30403112803f3f8e603f33c7f640066c603e764f003ffcc5204143b5f63e5d0ef042c780103ee27ae041874be03e5063303f324d903f0c23e03e0c13103f5585803ed11f203debf6203fdd00fa411690d041bc60aa3d1e9900405ec1d03ecc1070405de8503d3ca26040da55c03edbcfb040a41c3040d7d61a3ee09bd03d68040040e5516e4080b6fa3ed99fa63f089c203eed4f2e3fd9b1663fcc36d041f68e10402e2b103fcbdcd04102a0203fa644703f8df8203db7ad7040707f2e3e528bf93debfb693fbe47493e6a671f3ecdfdf73f503e393e1ed9693e0eca1d3fabb7733dda7ed93ff316f9404daed93f2cdb0b3e39ec393d3877a13edf3be93f6ddcb94035eba53ffded093f7e93b541474f89405b13493f663fa93cc42af93fae1185401eaef9 else
  if r = 183 then 0x3f98a388400000004000000039568a443ffffc7c3fffff4c3fffffce3ffffff63fffff5b3fffffbc3fffffd03ffffbf03ffffe704ca9c994400410f03c439cb040cdb60844face28329e99f8446f233c402477dc346fcea03cb0b1743cbad52842fcdd843fcea89045666ba84989083043894db4447c75644a3603803d582a08468625a846cda1e4477c6418459dd1b84a311bf44648753c49fc19e051ee5b384f58fbe458c70c984e173cc850bed33c4a7e6f0843c654b437e895e43c226b58423713683929e9303e889ebc3fa6c3004407d90c406e06f43e7fc2383db7d11032e834f0377051383d7bfbb855fa5ae04faa3b74505908e84ed38d544e4da4b4466ad4883d33aa983b98b63836a2da143d42a89032f85da83ec9ff3836ceab444b83856437cc9f243d4dfa2438d882ac37f06e403be6db9c21dab408433ecd0044a538323806d9dc456b71f041b4c3683f5a6d0c3c1ae5b831d04c884d5517b33a39084c51ab091c35f50ab04879015f4704650841a83f80410d4e584a8423303bbbbdb847aaa7c43ac9a17c3ee9e1544e1717784b32296c3747b8184cd198e34466aac2448bebc0414167743efd28273f2c6b7845c7fa3846c7db74430e5ff83b52b8903a05ca86458ae83c3550584440ed6fc047fbe2a63aa9389c54cd9024384bae684b082c4832bf43ec3cf73e6433aa9c9832b3e8bc396b869c3721063c320c6a1040f4c25748fe1fe84d474f2f2f1013484318ce70395087d4430b52902e77b31446a4db8835805ea4405672a04902556336a423d8300b0e9c486cc91c4220119f397e8256380ac3583828e02c3c147f2a3ee288004b98389c45a1fe3c3c2d10a84a6dfb8c418444183b9c5b942f25f4604504aec030b8ca4d2da461cd3cf6302532bad39a376d7d6139c0c145339d6b4530ef13913e4498b331e05fe93f7bdfb1434a4ed939200de5344522292c55dbf1392fa81d3cfb3fc54140c2674330d7b542baed574b669edd458df6cd4034b4f52d97280540a5dc57444d7df1 else
  0

def coeff (r i : ℕ) : ℤ :=
  (((packed r >>> (32*i)) % 4294967296 : ℕ) : ℤ) - 1073741824

def test (j : ℕ) : Bool :=
  ((List.range 184).all fun b =>
    if b < 181 ∨ b = j then
      (List.range (min b 181)).all fun a =>
        decide (coeff 0 a * coeff j b ≠ coeff 0 b * coeff j a)
    else decide (coeff 0 b = 0 ∧ coeff j b = 0))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem test_ok (j : ℕ) (hj : 181 ≤ j) (hj' : j < 184) : test j = true := by
  have h : j = 181 ∨ j = 182 ∨ j = 183 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem minor_lt (j : ℕ) (hj : 181 ≤ j) (hj' : j < 184)
    {a b : ℕ} (ha : a < 181 ∨ a = j) (hb : b < 181 ∨ b = j) (hab : a < b) :
    coeff 0 a * coeff j b ≠ coeff 0 b * coeff j a := by
  have h := List.all_eq_true.mp (test_ok j hj hj') b (List.mem_range.mpr (by omega))
  rw [if_pos hb] at h
  exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr (lt_min hab (by omega))))

theorem minor (j : ℕ) (hj : 181 ≤ j) (hj' : j < 184)
    {a b : ℕ} (ha : a < 181 ∨ a = j) (hb : b < 181 ∨ b = j) (hab : a ≠ b) :
    coeff 0 a * coeff j b ≠ coeff 0 b * coeff j a := by
  rcases lt_or_gt_of_ne hab with h|h
  · exact minor_lt j hj hj' ha hb h
  · exact Ne.symm (minor_lt j hj hj' hb ha h)

theorem away (j : ℕ) (hj : 181 ≤ j) (hj' : j < 184)
    {b : ℕ} (hb : b < 184) (h : ¬ (b < 181 ∨ b = j)) :
    coeff 0 b = 0 ∧ coeff j b = 0 := by
  have ht := List.all_eq_true.mp (test_ok j hj hj') b (List.mem_range.mpr hb)
  rw [if_neg h] at ht
  exact of_decide_eq_true ht

end OWDouble

namespace OWDouble

theorem solve_two {a b c d : ℤ} {x y : ℝ} (h : a * d ≠ b * c)
    (h₁ : (a : ℝ) * x + b * y = 0) (h₂ : (c : ℝ) * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  have h' : (a : ℝ) * d ≠ (b : ℝ) * c := by exact_mod_cast h
  constructor
  · refine (mul_eq_zero.mp (show ((a : ℝ) * d - b * c) * x = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr h')
    calc
      _ = d * ((a : ℝ) * x + b * y) - b * ((c : ℝ) * x + d * y) := by ring
      _ = 0 := by rw [h₁, h₂, mul_zero, mul_zero, sub_zero]
  · refine (mul_eq_zero.mp (show ((a : ℝ) * d - b * c) * y = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr h')
    calc
      _ = a * ((c : ℝ) * x + d * y) - c * ((a : ℝ) * x + b * y) := by ring
      _ = 0 := by rw [h₁, h₂, mul_zero, mul_zero, sub_zero]

theorem index_of {j : ℕ} {C : Finset ℕ}
    (h : C ∈ insert (ouRow j) ((range 181).image ouRow)) :
    ∃ i, (i < 181 ∨ i = j) ∧ ouRow i = C := by
  rcases mem_insert.mp h with rfl|h
  · exact ⟨j, Or.inr rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact ⟨i, Or.inl (mem_range.mp hi), rfl⟩

theorem two_terms {a b : ℕ} (ha : a < 184) (hb : b < 184) (hab : a ≠ b)
    {f : ℕ → ℝ} (hs : ∑ i ∈ range 184, f i = 0)
    (hf : ∀ i < 184, i ≠ a → i ≠ b → f i = 0) : f a + f b = 0 := by
  have hsub : ({a,b} : Finset ℕ) ⊆ range 184 := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_range, ha, hb, and_self]
  have he : ∑ i ∈ ({a,b} : Finset ℕ), f i = ∑ i ∈ range 184, f i := by
    apply sum_subset hsub
    intro i hi hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact hf i (mem_range.mp hi) hn.1 hn.2
  rw [sum_insert (by simpa using hab), sum_singleton, hs] at he
  exact he

theorem reduce
    (hk : ∀ r, r = 0 ∨ 181 ≤ r ∧ r < 184 → ∀ d : ℕ → ℝ,
      ∑ i ∈ range 184, (coeff r i : ℝ) * ouLin (ouRow i) d = 0)
    (hfull : ∀ w : ℕ → ℝ, (∀ i < 171, ouLin (ouRow i) w = 0) → ∀ x ∈ range 171, w x = 0)
    (hinj : ∀ i j : ℕ, i < 184 → j < 184 → ouRow i = ouRow j → i = j)
    (j : ℕ) (hj : 181 ≤ j) (hj' : j < 184)
    (F : Finset (Finset ℕ)) (hF : F ∈ (insert (ouRow j) ((range 181).image ouRow)).powersetCard 2)
    (d : ℕ → ℝ) (hv : ∀ C ∈ insert (ouRow j) ((range 181).image ouRow) \ F, ouLin C d = 0) :
    ∀ x ∈ range 171, d x = 0 := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hF
  obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hcard
  obtain ⟨a, ha, rfl⟩ := index_of (hsub (mem_insert_self A _))
  obtain ⟨b, hb, rfl⟩ := index_of (hsub (mem_insert_of_mem (mem_singleton_self B)))
  have ha' : a < 184 := by omega
  have hb' : b < 184 := by omega
  have hab : a ≠ b := fun h => hAB (congrArg ouRow h)
  have van : ∀ i, (i < 181 ∨ i = j) → i ≠ a → i ≠ b → ouLin (ouRow i) d = 0 := by
    intro i hi hia hib
    have hi' : i < 184 := by omega
    apply hv
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · rcases hi with hi|rfl
      · exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
      · exact mem_insert_self _ _
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hia (hinj i a hi' ha' e), fun e => hib (hinj i b hi' hb' e)⟩
  have lin : ∀ r, r = 0 ∨ r = j →
      (coeff r a : ℝ) * ouLin (ouRow a) d + (coeff r b : ℝ) * ouLin (ouRow b) d = 0 := by
    intro r hr
    refine two_terms ha' hb' hab (f := fun i => (coeff r i : ℝ) * ouLin (ouRow i) d)
      (hk r (by omega) d) ?_
    intro i hi hia hib
    by_cases h : i < 181 ∨ i = j
    · rw [van i h hia hib, mul_zero]
    · have hz := away j hj hj' hi h
      have e : coeff r i = 0 := by
        rcases hr with rfl|rfl
        · exact hz.1
        · exact hz.2
      rw [e, Int.cast_zero, zero_mul]
  obtain ⟨h₁,h₂⟩ := solve_two (minor j hj hj' ha hb hab) (lin 0 (Or.inl rfl)) (lin j (Or.inr rfl))
  apply hfull d
  intro i hi
  by_cases hia : i = a
  · exact hia.symm ▸ h₁
  by_cases hib : i = b
  · exact hib.symm ▸ h₂
  exact van i (Or.inl (by omega)) hia hib

end OWDouble

namespace OWDouble

def dotTest (r : ℕ) : Bool :=
  (List.range 171).all fun x => ouDot (coeff r) x == 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem dots (r : ℕ) (hr : r = 0 ∨ 181 ≤ r ∧ r < 184) : dotTest r = true := by
  have h : r = 0 ∨ r = 181 ∨ r = 182 ∨ r = 183 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem kernel (r : ℕ) (hr : r = 0 ∨ 181 ≤ r ∧ r < 184) (d : ℕ → ℝ) :
    ∑ i ∈ range 184, (coeff r i : ℝ) * ouLin (ouRow i) d = 0 := by
  have hz : ∀ x < 171, ouDot (coeff r) x = 0 := by
    simpa only [dotTest, List.all_eq_true, List.mem_range, beq_iff_eq] using dots r hr
  rw [ouDot_real]
  exact sum_eq_zero fun x hx => by rw [hz x (mem_range.mp hx), Int.cast_zero, zero_mul]

end OWDouble

theorem owDouble
    (hfull : ∀ w : ℕ → ℝ, (∀ i < 171, ouLin (ouRow i) w = 0) → ∀ x ∈ range 171, w x = 0)
    (hinj : ∀ i j : ℕ, i < 184 → j < 184 → ouRow i = ouRow j → i = j) :
    ∀ j : ℕ, 181 ≤ j → j < 184 →
    ∀ F ∈ (insert (ouRow j) ((range 181).image ouRow)).powersetCard 2,
    ∀ d : ℕ → ℝ, (∀ C ∈ insert (ouRow j) ((range 181).image ouRow) \ F, ouLin C d = 0) →
    ∀ x ∈ range 171, d x = 0 :=
  OWDouble.reduce OWDouble.kernel hfull hinj
