import Conjectures.TriangleLogSaving.Oa07.Linear
import Conjectures.TriangleLogSaving.Of01.Bucket

namespace OF01Proof
open OA07Frame Finset

def basisVec (m : Fin 4) : V := fun l => if l = m then 1 else 0

lemma eq_dot {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t) :
    (bil u a : ℝ) * x + (bil u b : ℝ) * y + (bil u c : ℝ) * z + (bil u d : ℝ) * t = 0 := by
  unfold bil; push_cast
  linear_combination (u 0 : ℝ) * he 0 + (u 1 : ℝ) * he 1 + (u 2 : ℝ) * he 2 + (u 3 : ℝ) * he 3

lemma kill0_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (hb : bil u b = 0) (hc : bil u c = 0) (hd : bil u d = 0) (ha : bil u a ≠ 0) : x = 0 := by
  have h := eq_dot (u := u) he
  rw [hb, hc, hd] at h
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast ha)

lemma kill1_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (ha : bil u a = 0) (hc : bil u c = 0) (hd : bil u d = 0) (hb : bil u b ≠ 0) : y = 0 := by
  have h := eq_dot (u := u) he
  rw [ha, hc, hd] at h
  simp only [Int.cast_zero, zero_mul, zero_add, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hb)

lemma kill2_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (ha : bil u a = 0) (hb : bil u b = 0) (hd : bil u d = 0) (hc : bil u c ≠ 0) : z = 0 := by
  have h := eq_dot (u := u) he
  rw [ha, hb, hd] at h
  simp only [Int.cast_zero, zero_mul, zero_add, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hc)

lemma kill3_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (ha : bil u a = 0) (hb : bil u b = 0) (hc : bil u c = 0) (hd : bil u d ≠ 0) : t = 0 := by
  have h := eq_dot (u := u) he
  rw [ha, hb, hc] at h
  simp only [Int.cast_zero, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd)

lemma nz0_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (hb : bil u b = 0) (hc : bil u c = 0) (_ha : bil u a ≠ 0) (hd : bil u d ≠ 0) (ht : t ≠ 0) :
    x ≠ 0 := by
  intro hx
  have h := eq_dot (u := u) he
  rw [hx, hb, hc] at h
  simp only [Int.cast_zero, zero_mul, mul_zero, zero_add] at h
  exact ht ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd))

lemma nz1_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (ha : bil u a = 0) (hc : bil u c = 0) (_hb : bil u b ≠ 0) (hd : bil u d ≠ 0) (ht : t ≠ 0) :
    y ≠ 0 := by
  intro hy
  have h := eq_dot (u := u) he
  rw [hy, ha, hc] at h
  simp only [Int.cast_zero, zero_mul, mul_zero, zero_add, add_zero] at h
  exact ht ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd))

lemma nz2_of_u {a b c d u : V} {x y z t : ℝ} (he : equation a b c d x y z t)
    (ha : bil u a = 0) (hb : bil u b = 0) (_hc : bil u c ≠ 0) (hd : bil u d ≠ 0) (ht : t ≠ 0) :
    z ≠ 0 := by
  intro hz
  have h := eq_dot (u := u) he
  rw [hz, ha, hb] at h
  simp only [Int.cast_zero, zero_mul, mul_zero, zero_add] at h
  exact ht ((mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd))

def candUs (v1 v2 v3 : V) : List V :=
  (List.finRange 4).flatMap fun m =>
    [normal v1 v2 (basisVec m), normal v1 v3 (basisVec m), normal v2 v3 (basisVec m)]

def canKill (target v1 v2 v3 : V) : Bool :=
  (candUs v1 v2 v3).any fun u =>
    bil u v1 == 0 && bil u v2 == 0 && bil u v3 == 0 && bil u target != 0

lemma canKill_ok {target v1 v2 v3 : V} (h : canKill target v1 v2 v3 = true) :
    ∃ u : V, bil u v1 = 0 ∧ bil u v2 = 0 ∧ bil u v3 = 0 ∧ bil u target ≠ 0 := by
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hu
  exact ⟨u, hu.1.1.1, hu.1.1.2, hu.1.2, hu.2⟩

def canForceNZ (target other1 other2 rhs : V) : Bool :=
  (List.finRange 4).any fun m =>
    let u := normal other1 other2 (basisVec m)
    bil u other1 == 0 && bil u other2 == 0 && bil u target != 0 && bil u rhs != 0

lemma canForceNZ_ok {target other1 other2 rhs : V} (h : canForceNZ target other1 other2 rhs = true) :
    ∃ u : V, bil u other1 = 0 ∧ bil u other2 = 0 ∧ bil u target ≠ 0 ∧ bil u rhs ≠ 0 := by
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm
  exact ⟨normal other1 other2 (basisVec m), hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩

-- Parent-child bundles for 179 rows (only Fin 2: single row or row + parent)
def bundle (i : ℕ) (u : Fin 2) : Finset ℕ :=
  if u.val = 0 then {i} else {i, label i}

def bv (i : ℕ) (u : Fin 2) : V :=
  if u.val = 0 then f4 i else fun l => f4 i l + f4 (label i) l

def token (i : ℕ) (u : Fin 2) : ℕ :=
  if u.val = 0 then 2 ^ pos i else 2 ^ pos i ||| 2 ^ pos (label i)

def validChoice (i : ℕ) (u : Fin 2) : Prop :=
  u.val = 0 ∨ 28 ≤ i

def choices (i : ℕ) : List (Fin 2) :=
  if i < 28 then [0] else [0, 1]

lemma choice_mem {i : ℕ} {u : Fin 2} (hu : validChoice i u) : u ∈ choices i := by
  fin_cases u <;> unfold validChoice choices at * <;> split_ifs at * <;> simp_all; omega

lemma token_ok {i r : ℕ} {u : Fin 2} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h; omega
  fin_cases u
  · simp only [token, bundle, ↓reduceIte, Nat.testBit_two_pow,
      decide_eq_true_eq, inj.eq_iff, mem_singleton]
    exact eq_comm
  · simp only [token, bundle, Nat.one_ne_zero, ↓reduceIte, Nat.testBit_or,
      Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, inj.eq_iff, mem_insert, mem_singleton]
    constructor <;> rintro (h | h) <;> simp [h]

lemma bsub {i : ℕ} (hi : i ∈ I) (u : Fin 2) : bundle i u ⊆ I := by
  rcases u with ⟨u, hu⟩
  interval_cases u <;> simp [bundle, insert_subset_iff, hi, parent_in i]

lemma bsize (i : ℕ) (u : Fin 2) : (bundle i u).card ≤ 2 := by
  rcases u with ⟨u, hu⟩
  interval_cases u
  · simp [bundle]
  · exact (card_insert_le ..).trans (by simp)

lemma bgroup {i r : ℕ} {u : Fin 2} (hr : r ∈ bundle i u) : label r = label i := by
  rcases u with ⟨u, hu⟩
  interval_cases u <;> simp only [bundle, ↓reduceIte, Nat.one_ne_zero, mem_insert, mem_singleton] at hr
  · rw [hr]
  · rcases hr with rfl | rfl
    · rfl
    · exact label_id i

lemma bdisj {i j : ℕ} (h : label i < label j) (u v : Fin 2) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h.ne ((bgroup ha).symm.trans (bgroup hb))

lemma bweight {i : ℕ} {u : Fin 2} (hu : validChoice i u) (l : Fin 4) :
    ∑ r ∈ bundle i u, (f4 r l : ℝ) = (bv i u l : ℝ) := by
  fin_cases u
  · simp [bundle, bv]
  · have h28 : 28 ≤ i := hu.resolve_left (by decide)
    have hne : i ≠ label i := by have := label_lt i; omega
    simp [bundle, bv, hne]

-- Reps and paired on a touching clique A subset I
def reps (A : Finset ℕ) : Finset ℕ :=
  A.filter fun i => ∀ j ∈ A, label j = label i → j ≤ i

lemma rep_fam {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) :
    Family (reps A) := by
  refine ⟨(filter_subset ..).trans sub, fun i hi j hj => pairs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1, ?_⟩
  intro i hi j hj he
  have hi' := mem_filter.mp hi
  have hj' := mem_filter.mp hj
  exact le_antisymm (hj'.2 i hi'.1 he) (hi'.2 j hj'.1 he.symm)

def paired (A : Finset ℕ) (i : ℕ) : Fin 2 :=
  if i ∈ A ∧ 28 ≤ i ∧ label i ∈ A then 1 else 0

lemma paired_valid (A : Finset ℕ) (i : ℕ) : validChoice i (paired A i) := by
  unfold paired validChoice
  split_ifs with h
  · exact Or.inr h.2.1
  · exact Or.inl rfl

lemma cover {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j)
    {r : ℕ} (hr : r ∈ A) :
    ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  let S := A.filter fun j => label j = label r
  have hSne : S.Nonempty := ⟨r, mem_filter.mpr ⟨hr, rfl⟩⟩
  let i := S.max' hSne
  have hiS : i ∈ S := max'_mem S hSne
  obtain ⟨hiA, hil⟩ := mem_filter.mp hiS
  have hiRep : i ∈ reps A := by
    refine mem_filter.mpr ⟨hiA, fun j hj hjl => ?_⟩
    exact le_max' S j (mem_filter.mpr ⟨hj, hjl.trans hil⟩)
  refine ⟨i, hiRep, ?_⟩
  have hrle : r ≤ i := le_max' S r (mem_filter.mpr ⟨hr, rfl⟩)
  rcases hrle.eq_or_lt with heq | hrlt
  · rw [heq]; unfold bundle; split_ifs <;> simp
  have hri : r < 179 := mem_range.mp (sub hr)
  have hii : i < 179 := mem_range.mp (sub hiA)
  have htouch := touched (sub hr) (sub hiA) (pairs r hr i hiA)
  have hr28 : r < 28 := by
    by_contra hge
    have h28i : 28 ≤ i := by omega
    have heq := brothers ⟨r, hri⟩ ⟨i, hii⟩ (show 28 ≤ r by omega) h28i hil.symm htouch
    have : r = i := congrArg Fin.val heq
    omega
  have hi28 : 28 ≤ i := by
    by_contra hlt
    have heq1 : label r = r := low hr28
    have heq2 : label i = i := low (by omega)
    omega
  have hrlab : r = label i := by rw [← low hr28, hil]
  have hlabA : label i ∈ A := hrlab ▸ hr
  unfold paired
  simp only [hiA, hi28, hlabA, and_self, ↓reduceIte, bundle]
  rw [hrlab]; simp

-- 11 exact x-annihilators for killing parent-child dependent quads
def killXEntries : List (ℕ × ℤ × ℤ × ℕ) :=
  [
    (33, 22, 18, 0x80000800008000080000800007fff57fff57fff5800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800008000080000800007fff5800007fff5800008000080000800008000080000800008000080000800008000080000800008000080000800007fff58000080000800008000080000800008000080000800007fff580000800008000080000800008000080000800008000080000800008000080000800038000e8000380003800038000380003800038000380003800038000380003800038000380003800038000380003800038000380003800038000380003800038000380003),
    (77, 4048, 2446, 0x8000080000800008091c806e07f4247f7ec7f38a7fce87f2f07fa807f1907efd8807a680b168077a807fe80a5081096805ac800007fce8804e67fb887f59a800007feb67fd6c801767fb5c7f978804d08048e803c87fbe07fbb4800847f89c7f6b87f6347f0887f466800007f6767fb9e7fcbc8143280932810ee800007fa6a7fe488082a7f3cc7f6fa7f3f87f978804788039c8006e7fc2280000806b47fc22808567f3b67f64a7f726806048069e7fcbc7ffea7fdf07fbe07fc0c7f8187fdda813ae80f62810ac8118881222801e4805ee8004280a667f7688018c80042804ba7f8187fad87fe067f94c80512808568048e806b4803707f6b8801087f97880bc680dc07fb1a7fca67ec52814e27f4667f1a67f56e7f9e67fecc804ba80fa47fc908006e7f1227f6607ff247f0047fb04804d07fef87fd147fcbc80e2e7ef547f7267fa127f978822088027e7fc7a8039c806467f90a7ef127fdf0802d6803b2806727ff9280c1e7ef3e7f7267fb72812e8810d8807647faac8034180f8b80cf7811b17fded7fb43806b18092f7ff4d8019f80c89804498024f7f581800ef80b6b802ff7ff0b803c57fbb1802398087f7ebb57fc617fb43804497f9b77fc09),
    (81, 80, 10, 0x8000080000800007ffac7ff9880094800ac800967ffa8800007ffd880090800c88000a7ffea7ffe67ffe27ffc87ff7a7ffcc800007ffb87ffc27ffe88006e800008000a800748007a8005c800487ff807ff6a7ffc87ffa87fffc7ffdc80034800188007c800d08004280000800727ffd2800547ffee800167ffea800008009e8005880026800c48007e800a8800487ffa07ffac7ffda7fff6800008001c8006e7ffaa80062800368002a7ff047ff127ff247ffde800187fff88004c800307ff8e7ff727ffa67ffc47ffa87ff667ffec7ff7a7ffc67ff6a800207fff4800168001e80020800107ffe27ffec7ffee7ffba800427ffd48000880090800287ffd07ffba7ffb88003e7fff2800b67ff9e8006a800b28004a8001a8000c7fece7ff247ff707ffa28008e800507ffec800fc7ffd47ffb8800408000c7fff480012800747ffca80026800507fed88001a7ffb68006c8002280076800be7ff207ffca7ffc67ffe68001e7ff8a8006a8004a800867ff307ff187ff7c8010c7ffcb7ff397ffbd7ff237ffa7800017ffbb7ff658001f7fffd7ff7b7ffa37ffed7ffd37ff957ff417fff57ffb18006f801738007380075800ef800bb800a18006b8003d8003b),
    (93, 101200, -73990, 0x80000800008000088a04804d07bccc7a884764067f6b872ae0780d077db8719b0836928608285d968573a8a5588ff528388c800007e6e88169a7d2f86ebb6800007d49a771dc7f492763c4775d08bc6089bfa7ebb876d3876cb47a2ac7733c78d3070d24665e8756ca8000074d2a8224a7c6c48e29e80bc68b14a80000749367a3e08381e76cb47d51e784f0813f08a3a08816c809328928680000823ec756468111a608aa6281e64a529957498f5a8f334886268118885a687dc6c73270811469b68a9627e93ed4970d89b9ce8157c8bfba820668ecc279f1083bfc8206685d3e7b8d87e0b88316a7fbb485e46877e27c6828929c87900765a87c3d87c4e08332290e887c1de79efa736a6923ee6e03271f1a7ffea737da833bc981c69a2847e5e0868127257670da884c7c70a646dc5485d807d5607b7fc75ffc871b27ed9c796627ee3679570acec87efc28a35e7749c861e27db4e746ce8df188ae8a8032e84aae7d72e8aac26a93278e7a8888e9555896ec89526c6eb1c8268389a718e9ad8c08383e0f7b79188fb38c69d7abf78510d8d0ab8396b7b4fd77ec382775846e97ee6580a1188ed75de7b6f6fb7ef1559eb76d5a36a2d974c3b7249d7337b),
    (96, 10120, -3970, 0x800008000080000808c480fa47fa127e9927ebce7f59a7eb607edf47edc87eed0806e080eb280a248044c803b2810ee800f2800007fd82801ce7f8027f9fc80000804ba7fd987ffea801347fb9e8095e80a5080d268073880a7c807fe80bf280c4a806468016080aea800007f5847f6607f2f0811888013481448800007f77e7fd14806f67ecd67edb27e7987f1bc807fe80a7c807a67fa6a80000803187fa6a80d948023c80a928081481c0481e6c8187e7f9ba7f3cc7f3747f424803f4809328136c8082a80d5280cce80f367fbb47fe067ff0e806047ed707e4967f52c7f5427fc0c7fd2a800007f6fa8164280b9a812387fd2a807d27eea47ee627fb9e8195a8098a7f450808567ec9480c607f7267ea2c7e97c809327fb3081ec481ef080dec809a07f0047f9207fc907e99280fa47fd827f5f27f450808ae80b427dcf07ec687fa127f5b0817768040a7f5dc806887ff667da467e5ca82b247f79482092807fe7fe48812d28002c7f05c7edc881642823c07fdf07f09e7fd79814ef8108d80db77f5ff7fb27803518016d7f5917f1037f3297ff9f801997f1f57fe138104b7f6837fc717f1b37df39809297f8bf7ee597ff9f805097ff9f7e91b7fe3f),
    (100, 400, -230, 0x80000800008000080004800687ff447ff2c7ff2e8008080050800507ff707ff888005a800528007e8000a80010800727ffe4800007ff808002a7fff07fff6800007ffba7ffdc7ffea7fff47ffb8800808000a800b0800808007c8004c7ffa47ffe87ffac7ffd07ffd2800007ffca7ff7a7ffd48009e7ffd68002a800007ffee7ffd0800667ffb47ffbe7ffa88005880088800cc8008a80046800008000c7ffce800427ffda800067ffc2800d480062800147ffe67ffc07ffe07ffb48004880086800ca800968008c800808005e7ff9c7ffd27ffae7ffe27ff687ffbc7ffae7ff2e8003080018800327ff9c7fffe7ffba7ffd280004800487ffc080000800088014a800207ffae800727ff5e7fffe7ff5a7ffb27ff7a800727ff7c8007e7ffec801088004a800267ffb08003c7ff54800047fff87ffc08006c8005c800527feec800727ff767ff60800b08004a7ffbe800348001a7ffee7ff56800407ffd28009e8002e7ffce801028004a7ff2a7ffb6800f8800708005c7ff6c7ffb3800597ff5d800337ff5f7ffb97ffc37ffdd7ff5f7ff6d8002b800038006d7ffd37fffd800297ff4d7ffe17ffff7ff73800237ff957ff578002b800317ffdb7fff57ffe3),
    (108, 4400, -18430, 0x8000080000800007f794804787f7ec7f6e47fb4680e18814a080c0880268803707f6fa7f6a27f886804ba800b08009a807648000080bb07fd82807e880c76800008014a7fe747f22a7ff7c8058080580804ba80790816b080dec80bdc80d3c8102880d9480f208138280000801fa807227fe1c7e8b67f9e67ec5280000803867fdf07f77e80dec80a0e80d6880c607fd408002c801a27feb6800007f7ec802267fe8a813da815be812d2800847ffea809748032e805d8807388055481448812a67ea9a7f0f67ec3c7ebb87ee8e7fbb47f9ba800c67f1d2802107fd147f82e7f2ae80aa8809a0806728044c7f3067f8b27f1227f7947f1e8805d880000808f08014a7f030800c6811ca805ee7ea6e805c2812227fe8a811ca802ec8011e7ff24813f08077a81fb680dc080294801348115c7ffa87fd40804a4815247ee0a80554811ca806f680a507e5307fee280a0e7f9a47f43a80c1e8059680b587f9ba8027e7fdae802267fe32818aa803b28011e7f9787eb087fb5c80ad47f2577f52d7e1c17ef3f7f7537ee4d7ea6f7efd97eebb7eb097e64f7f5c77f609804e77f9d17ea857f2417f89d7e46b7ef977ee8f7db918082b7f77f7fc0d7eb77802117fcff),
    (116, 101200, -170410, 0x80000800008000086bc4935b86060059cd06a98ab2e84a57d8ae158668505e9787ab5a759068922e8369286ccc970968e5a0800009da8c972fe940e47afa6800007322e537ec507b66083c683fca68dca7ef28bf4cadce080ef48d4c866430789ec64280554f8700ae8000068362993227187c71ace8140667a72800005fcfa63d0066e6a55b28623d264ac07d4008997c8858c8570e85e1a800006bec4683ba83b627a8f287afa88eeabae0cacb42bde0083c1279bf8864606bfcc7b8d8a114a8833a8dd4a74660785cc8a4ea88534a7e6e8af92a03328e3907c6986c16e60eda896388a10c8f71286fb8708c285ef66145a8b4d075e9c74ea078bfcad6dc8678e865947175e82a0668f968313e777466678a86ef27d41674d14cde2e9e3d4b94708f922788ce7e7f0856cc4afa08d2e4963f46624c90f64945e072576751e4bbd426fd1273dc8a1fa46e89e9837e6052475cce822fa68a9aaf9c07fe32890a27c9f26ef269b086742da799d25c04ea50cc9d1189fea4428307f36d8f4775d95f9fdc187e4d74a377268d9b80f6bb217af1b9f8c598151852e793cbd9bf1ba2e4f7f9b3955935b1952419560a9d547cb5b8a14b7d9670cb5cc917ee5b713d1),
    (157, 400, 370, 0x80000800008000080004800687ff447ff2c7ff2e8008080050800507ff707ff888005a800528007e8000a80010800727ffe4800007ff808002a7fff07fff6800007ffba7ffdc7ffea7fff47ffb8800808000a800b0800808007c8004c7ffa47ffe87ffac7ffd07ffd2800007ffca800428009c8009e7ffd68002a800007ffee7ffd0800667ffb47ffbe7ffa87ff907ffc0800047ffc27ff7e800008000c7ffce800427ffda800067ffc28000c7ff9a7ff4c7ffe67ffc07ffe07ffb48004880086800027ffce7ffc47ffb87ff967ff9c7ffd27ffae7ffe27ff687ffbc7ffae7fff68003080018800327ff9c7fffe7ffba7ffd280004800487ffc080000800088014a7ff587ffae800727ff5e7fffe7ff5a7ffb27ff7a80072800447ffb67ffec800408004a800267ffb08003c7ff54800047fff87ffc08006c8005c800527feec800728003e800287ffe88004a7ffbe800348001a7ffee7ff567ff787ffd28009e8002e7ffce8003a8004a7fff27ffb680030800708005c7ff6c80017800bd7ffc1800977ffc38001d80027800417ffc37ffd18008f800678000980037800618008d8007980045800638009f800877fff9800838008f800958003f8005980047),
    (160, 101200, -188910, 0x8000080000800006db4c72cf0908dc8fac494c267ef8096fd08d52099548a2ce07330a6a1fa6e9a6757226eaf0672e2793e4800008c4f877dfa88b909d5a680000852128db7c807228d8648d788729d87798272c408706884e8c7fecc8f3e48eb209c9b4aa48093f9a8000095a6a7ea9a7fd145852e7cd8e640028000095e5e88fb07989e9d9dc939969e4008ff106fdd8739d47e9ea7e17e800007b11c91dbe71c5aac9e2a5d16a211a5b6145d1aa6d0a47cb7e8a2f0848e08e93c9933882f2e5d5726aa666a76465b986281e7d9546dd727b056651e289d1876e147b056714f690cd08b9f88316a82f44758ae77b3a84efa7426c71fe09d850844c088878693326e0488a98e87682a03065cd5e9b632a67ea89f129089a7a14c5f06e575747bb9878b0aac0169eb907cd4ca5e8c91b14788b8822088509c929846aa929b77c8d50a8749e8b7e83fbd88148a81566846a47800a944969c7e670fb86d4da7666e7b99e835b666052a87e28dcf28ed465fec850e8064674a52dc6ef4f5a8d55a6f15424f750137afe561eff5ec61769db76c595ccd76e4ff7cc4186de770c715d9fd756b173b056ee1ba41bf8163f70011a5f2390e6f98a457d22f898c986bd7),
    (162, 4600, -31530, 0x8000080000800007f2087ffb4801427f8e2804a681a3e82d3c8218480dd0814a07f9e87f7f67fc507f7407ef627f7267fec28000080e627fe72809328198c800008065e802ac7eb5e806c0807e27f64e7ffd880e168288081abc8138e813ea81afa8199282aa0822aa8000080ccc7fa847ed647e4107f8607e4dc80000807967ff447f1ca80d4280b26808e080e2c7fa668052c808e67fd8a800007eeb4802ee7fcdc8318083a2682f607f2387ef8c804927ff96800d8802c48028482b7c826e27ea907f15a7ea167e6ae7e9667f8947f1727ff727e8407ff907e8ba7f1f87d9ae8170080aea808fc800967f5367f9167f3fc7ec5e7e87e80650803b68164280b727f4727fedc81e36813a47dec081f12819e8808308234a7f1947f8687e49482444803b0830f0819dc7ff748090e82ca07f7067f296818048300e7eca280928823e080142800287cd3e7fda27fc80801387e9c2805a28153680b447e650810027f3367f5d87fda6840a07fe807ff707ec3a7ea047f0947fd827e6a97df077bd957d8ab7e4e37ef977d9c17dfd57eb557d8537d1417efc38001d800697f3eb7e61b7e2e77f5697c44f7f1a97ed317bc5b805517f6f3809a57df977fb8b7fea3)
  ]

def killXPt (idx : Fin 11) : ℕ := (killXEntries.getD idx.val (0, 0, 0, 0)).1
def killXDen (idx : Fin 11) : ℤ := (killXEntries.getD idx.val (0, 0, 0, 0)).2.1
def killXTot (idx : Fin 11) : ℤ := (killXEntries.getD idx.val (0, 0, 0, 0)).2.2.1
def killXVec (idx : Fin 11) (i : ℕ) : ℤ := getS20 (killXEntries.getD idx.val (0, 0, 0, 0)).2.2.2 i

def checkKillXEntry (entry : ℕ × ℤ × ℤ × ℕ) : Bool :=
  let x := entry.1
  let den := entry.2.1
  let tot := entry.2.2.1
  let p := entry.2.2.2
  (den != 0) &&
  ((List.range 179).foldl (fun acc i => acc + getS20 p i) 0 == tot) &&
  (List.zip (List.range 171) columnTable).all fun (y, cs) =>
    let s := cs.foldl (fun acc i => acc + getS20 p i) 0
    tot - 2 * s == (if y == x then den else 0)

def checkKillXAll : Bool := killXEntries.all checkKillXEntry

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma checkKillXAll_ok : checkKillXAll = true := by decide +kernel

lemma killXEntries_len : killXEntries.length = 11 := by decide +kernel

lemma killX_eq (d : ℕ → ℝ) (idx : Fin 11) :
    ∑ i ∈ I, (killXVec idx i : ℝ) * score d i = (killXDen idx : ℝ) * d (killXPt idx) := by
  have hmem : killXEntries.getD idx.val (0, 0, 0, 0) ∈ killXEntries := by
    rw [List.mem_iff_getElem]
    exact ⟨idx.val, by rw [killXEntries_len]; exact idx.isLt, by simp [List.getD, killXEntries_len, idx.isLt]⟩
  have hchk := List.all_eq_true.mp checkKillXAll_ok _ hmem
  dsimp only [checkKillXEntry] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨_, htot⟩, hcols⟩ := hchk
  have hvtot : (∑ i ∈ I, killXVec idx i) = killXTot idx := by
    rw [I, ← foldl_range_int_eq_sum]; exact htot
  have he (i : ℕ) :
      (killXVec idx i : ℝ) * score d i =
        ∑ y ∈ D, ((killXVec idx i : ℝ) - 2 * if hit y i then (killXVec idx i : ℝ) else 0) * d y := by
    rw [score, R, sum_filter]
    simp only [sub_mul, mul_assoc, ite_mul, zero_mul, sum_sub_distrib, ← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum, mul_ite, mul_zero]
  simp_rw [he]
  rw [sum_comm]
  have hptD : killXPt idx ∈ D := by
    have : ∀ k : Fin 11, killXPt k < 171 := by decide +kernel
    exact mem_range.mpr (this idx)
  have hrhs : (killXDen idx : ℝ) * d (killXPt idx) =
      ∑ y ∈ D, if y = killXPt idx then (killXDen idx : ℝ) * d y else 0 := by
    rw [sum_ite_eq' D (killXPt idx) (fun y => (killXDen idx : ℝ) * d y), if_pos hptD]
  rw [hrhs]
  refine sum_congr rfl fun y hy => ?_
  have hy' : y < 171 := mem_range.mp hy
  have hlenC : columnTable.length = 171 := columnTable_len
  have hzipC : (y, cols y) ∈ List.zip (List.range 171) columnTable := by
    rw [List.mem_iff_getElem]
    exact ⟨y, by simp [hlenC, hy'], by simp [cols, hlenC, hy']⟩
  have hcy := beq_iff_eq.mp (List.all_eq_true.mp hcols _ hzipC)
  have hnd : (cols y).Nodup := cols_nodup ⟨y, hy'⟩
  have hsum_in : (∑ i ∈ traceCol y, killXVec idx i) =
      (cols y).foldl (fun acc i => acc + killXVec idx i) 0 := by
    rw [point_eq hy, points, foldl_fn_int_eq_sum, zero_add, List.sum_toFinset _ hnd]
  have hc_int : (∑ i ∈ I, killXVec idx i) - 2 * (∑ i ∈ traceCol y, killXVec idx i) =
      if y = killXPt idx then killXDen idx else 0 := by
    rw [hvtot, hsum_in]
    dsimp only at hcy
    simpa [killXTot, killXDen, killXPt, killXVec] using hcy
  have hc_real : (∑ i ∈ I, (killXVec idx i : ℝ)) - 2 * (∑ i ∈ traceCol y, (killXVec idx i : ℝ)) =
      if y = killXPt idx then (killXDen idx : ℝ) else 0 := by
    have h1 : ((∑ i ∈ I, killXVec idx i) - 2 * (∑ i ∈ traceCol y, killXVec idx i) : ℤ) =
        if y = killXPt idx then killXDen idx else 0 := hc_int
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h2
    split_ifs at h2 ⊢ <;> simpa using h2
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← sum_filter]
  change ((∑ i ∈ I, (killXVec idx i : ℝ)) - 2 * (∑ i ∈ traceCol y, (killXVec idx i : ℝ))) * d y = _
  rw [hc_real]
  split_ifs <;> ring

-- 173 parent-child dependent quads
def pcDepQuads : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (29, 82, 171, 0, 1, 1, 90),
    (0, 83, 177, 0, 1, 0, 86),
    (0, 84, 178, 0, 1, 0, 107),
    (80, 1, 177, 1, 0, 0, 86),
    (80, 83, 27, 1, 1, 0, 38),
    (80, 83, 27, 1, 1, 0, 90),
    (80, 83, 177, 0, 1, 0, 86),
    (80, 83, 177, 1, 0, 0, 86),
    (80, 83, 177, 1, 1, 0, 86),
    (84, 139, 22, 1, 1, 0, 134),
    (84, 139, 22, 1, 1, 0, 175),
    (2, 118, 27, 0, 1, 0, 105),
    (86, 12, 62, 0, 0, 1, 177),
    (86, 125, 19, 0, 1, 0, 177),
    (86, 12, 167, 0, 0, 1, 177),
    (86, 125, 24, 0, 1, 0, 177),
    (86, 125, 167, 0, 0, 1, 177),
    (86, 125, 167, 0, 1, 0, 177),
    (86, 125, 167, 0, 1, 1, 177),
    (88, 12, 172, 1, 0, 0, 42),
    (88, 123, 26, 0, 1, 0, 19),
    (2, 123, 27, 0, 1, 0, 18),
    (2, 123, 27, 0, 1, 0, 86),
    (2, 123, 27, 0, 1, 0, 177),
    (2, 123, 177, 0, 1, 0, 18),
    (2, 123, 177, 0, 1, 0, 27),
    (2, 123, 177, 0, 1, 0, 86),
    (2, 123, 177, 0, 1, 1, 18),
    (2, 123, 177, 0, 1, 1, 86),
    (2, 124, 176, 0, 1, 1, 163),
    (86, 12, 27, 1, 0, 0, 18),
    (86, 125, 27, 0, 1, 0, 177),
    (86, 125, 27, 1, 0, 0, 18),
    (86, 125, 27, 1, 1, 0, 18),
    (87, 124, 176, 0, 1, 1, 163),
    (87, 124, 176, 1, 1, 1, 163),
    (86, 13, 167, 0, 0, 1, 177),
    (2, 127, 177, 0, 1, 0, 86),
    (86, 13, 27, 1, 0, 0, 18),
    (86, 127, 27, 0, 1, 0, 177),
    (86, 127, 27, 1, 0, 0, 18),
    (86, 127, 27, 1, 1, 0, 18),
    (86, 17, 62, 0, 0, 1, 177),
    (86, 139, 19, 0, 1, 0, 177),
    (86, 139, 62, 0, 0, 1, 177),
    (86, 139, 62, 0, 1, 0, 35),
    (86, 139, 62, 0, 1, 0, 177),
    (86, 139, 62, 0, 1, 1, 177),
    (86, 17, 167, 0, 0, 1, 177),
    (86, 17, 27, 1, 0, 0, 18),
    (86, 139, 27, 0, 1, 0, 177),
    (86, 139, 27, 1, 0, 0, 18),
    (86, 139, 27, 1, 1, 0, 18),
    (2, 18, 177, 0, 0, 1, 86),
    (3, 118, 27, 0, 1, 0, 105),
    (90, 118, 27, 0, 1, 0, 105),
    (90, 118, 27, 1, 1, 0, 105),
    (90, 123, 23, 0, 1, 0, 81),
    (91, 124, 23, 0, 1, 0, 22),
    (90, 123, 27, 1, 1, 0, 175),
    (90, 36, 163, 0, 1, 1, 67),
    (91, 136, 23, 0, 1, 0, 111),
    (3, 136, 169, 0, 1, 1, 91),
    (3, 138, 64, 0, 1, 0, 147),
    (90, 141, 27, 1, 1, 0, 175),
    (91, 38, 148, 0, 1, 1, 159),
    (4, 121, 177, 0, 1, 0, 86),
    (4, 124, 147, 0, 1, 0, 106),
    (4, 123, 177, 0, 1, 0, 86),
    (4, 124, 176, 0, 1, 1, 163),
    (33, 122, 175, 0, 1, 0, 104),
    (93, 123, 27, 1, 1, 0, 2),
    (93, 123, 27, 1, 1, 0, 18),
    (93, 123, 27, 1, 1, 0, 86),
    (93, 123, 27, 1, 1, 0, 177),
    (95, 125, 27, 1, 1, 0, 159),
    (96, 12, 177, 1, 0, 0, 86),
    (96, 124, 27, 1, 1, 0, 175),
    (95, 127, 22, 0, 1, 0, 86),
    (95, 127, 22, 0, 1, 0, 177),
    (95, 127, 23, 0, 1, 0, 109),
    (95, 127, 23, 1, 1, 0, 0),
    (4, 127, 177, 0, 1, 0, 86),
    (96, 13, 177, 1, 0, 0, 86),
    (4, 141, 147, 0, 1, 0, 64),
    (95, 137, 22, 1, 1, 0, 72),
    (95, 137, 22, 1, 1, 0, 175),
    (4, 140, 177, 0, 1, 0, 86),
    (96, 17, 177, 1, 0, 0, 86),
    (96, 140, 177, 0, 1, 0, 86),
    (96, 140, 177, 1, 0, 0, 86),
    (96, 140, 177, 1, 1, 0, 86),
    (92, 18, 152, 0, 0, 1, 76),
    (96, 143, 153, 0, 0, 1, 91),
    (96, 143, 153, 0, 0, 1, 131),
    (4, 18, 157, 0, 0, 1, 72),
    (4, 18, 157, 0, 0, 1, 175),
    (95, 18, 22, 1, 0, 0, 133),
    (94, 18, 26, 1, 0, 0, 167),
    (96, 18, 177, 1, 0, 0, 86),
    (97, 13, 156, 1, 0, 1, 19),
    (97, 128, 156, 1, 0, 1, 19),
    (97, 128, 156, 1, 1, 1, 19),
    (5, 127, 177, 0, 1, 0, 86),
    (97, 14, 156, 1, 0, 1, 19),
    (97, 138, 27, 1, 1, 0, 175),
    (101, 17, 177, 1, 0, 0, 86),
    (97, 18, 156, 1, 0, 1, 19),
    (5, 142, 177, 0, 1, 0, 86),
    (100, 143, 175, 1, 0, 0, 164),
    (101, 18, 177, 1, 0, 0, 86),
    (101, 142, 177, 0, 1, 0, 86),
    (101, 142, 177, 1, 0, 0, 86),
    (101, 142, 177, 1, 1, 0, 86),
    (105, 116, 22, 0, 1, 0, 159),
    (105, 116, 159, 0, 1, 0, 22),
    (105, 116, 159, 1, 1, 1, 175),
    (106, 120, 25, 0, 1, 0, 103),
    (7, 118, 27, 0, 1, 0, 105),
    (7, 121, 177, 0, 1, 0, 86),
    (105, 119, 27, 1, 1, 0, 9),
    (107, 11, 177, 1, 0, 0, 86),
    (107, 121, 177, 0, 1, 0, 86),
    (107, 121, 177, 0, 1, 1, 178),
    (107, 121, 177, 1, 0, 0, 86),
    (107, 121, 177, 1, 1, 0, 86),
    (7, 123, 177, 0, 1, 0, 35),
    (7, 123, 177, 0, 1, 0, 62),
    (7, 123, 177, 0, 1, 0, 86),
    (7, 124, 176, 0, 1, 1, 163),
    (105, 125, 27, 0, 1, 0, 109),
    (105, 125, 27, 0, 1, 0, 143),
    (107, 12, 177, 1, 0, 0, 86),
    (107, 123, 177, 0, 1, 0, 86),
    (107, 123, 177, 1, 0, 0, 86),
    (107, 123, 177, 1, 1, 0, 86),
    (7, 126, 174, 0, 1, 0, 48),
    (7, 127, 27, 0, 1, 0, 24),
    (7, 127, 177, 0, 1, 0, 86),
    (7, 71, 24, 0, 1, 0, 62),
    (7, 139, 22, 0, 1, 0, 159),
    (7, 139, 22, 0, 1, 0, 165),
    (105, 141, 22, 0, 1, 0, 0),
    (7, 140, 24, 0, 1, 0, 112),
    (7, 140, 177, 0, 1, 0, 86),
    (7, 141, 27, 0, 1, 0, 173),
    (107, 17, 177, 1, 0, 0, 86),
    (8, 116, 22, 0, 1, 0, 4),
    (8, 116, 22, 0, 1, 0, 18),
    (8, 118, 70, 0, 1, 1, 95),
    (8, 118, 70, 0, 1, 1, 172),
    (110, 118, 70, 0, 1, 1, 160),
    (8, 118, 27, 0, 1, 0, 105),
    (8, 122, 172, 0, 1, 0, 95),
    (109, 129, 166, 1, 1, 1, 6),
    (8, 129, 172, 0, 1, 0, 95),
    (8, 18, 152, 0, 0, 1, 94),
    (9, 121, 177, 0, 1, 0, 86),
    (112, 11, 177, 1, 0, 0, 86),
    (112, 121, 177, 0, 1, 0, 86),
    (112, 121, 177, 1, 0, 0, 86),
    (112, 121, 177, 1, 1, 0, 86),
    (113, 119, 27, 1, 1, 0, 175),
    (9, 127, 177, 0, 1, 0, 86),
    (112, 13, 177, 1, 0, 0, 86),
    (112, 127, 177, 0, 1, 0, 86),
    (112, 127, 177, 1, 0, 0, 86),
    (112, 127, 177, 1, 1, 0, 86),
    (9, 139, 23, 0, 1, 0, 89),
    (9, 141, 165, 0, 1, 1, 88),
    (9, 140, 177, 0, 1, 0, 86),
    (112, 17, 177, 1, 0, 0, 86),
    (113, 145, 152, 1, 1, 1, 173)
  ]

def pcQuadsFor (i : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  pcDepQuads.filter fun q => q.1 == i

def pcExcMask (qs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (i j k : ℕ) (u v w : Fin 2) : ℕ :=
  let base := token i u ||| token j v ||| token k w
  qs.foldl (fun acc q =>
    if q.1 == i && q.2.1 == j && q.2.2.1 == k &&
       q.2.2.2.1 == u.val && q.2.2.2.2.1 == v.val && q.2.2.2.2.2.1 == w.val
    then acc ||| 2 ^ pos q.2.2.2.2.2.2 else acc) base

lemma pcExcMask_bit {i j k r : ℕ} {u v w : Fin 2}
    (hb : (pcExcMask (pcQuadsFor i) i j k u v w).testBit (pos r) = true) :
    r ∈ bundle i u ∪ bundle j v ∪ bundle k w ∨ (i, j, k, u.val, v.val, w.val, r) ∈ pcDepQuads := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h; omega
  have hfold : ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℕ),
      (∀ q ∈ L, q ∈ pcDepQuads) →
      (L.foldl (fun a q =>
        if q.1 == i && q.2.1 == j && q.2.2.1 == k &&
           q.2.2.2.1 == u.val && q.2.2.2.2.1 == v.val && q.2.2.2.2.2.1 == w.val
        then a ||| 2 ^ pos q.2.2.2.2.2.2 else a) acc).testBit (pos r) = true →
      acc.testBit (pos r) = true ∨ (i, j, k, u.val, v.val, w.val, r) ∈ pcDepQuads := by
    intro L
    induction L with
    | nil => intro acc _ h; exact Or.inl h
    | cons q rest ih =>
      intro acc hsub h
      rcases ih _ (fun q' hq' => hsub q' (List.mem_cons_of_mem _ hq')) h with hacc | hex
      · dsimp only at hacc
        split_ifs at hacc with hcond
        · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hacc
          rcases hacc with h1 | h2
          · exact Or.inl h1
          · right
            have hr : q.2.2.2.2.2.2 = r := inj h2
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases q with ⟨q1, q2, q3, q4, q5, q6, q7⟩
            dsimp only at hcond hr
            rcases hcond with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            subst hr
            exact hsub _ (List.mem_cons_self ..)
        · exact Or.inl hacc
      · exact Or.inr hex
  rcases hfold (pcQuadsFor i) _ (fun q hq => (List.mem_filter.mp hq).1) hb with hbase | hex
  · left
    simp only [Nat.testBit_or, Bool.or_eq_true, token_ok, mem_union] at hbase ⊢
    exact hbase
  · exact Or.inr hex

def pcTcheck (qs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (i j k : ℕ) : Bool :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    (u.val == 0 && v.val == 0 && w.val == 0) ||
    (i == 86 && j == 127 && k == 177 && u.val == 0 && v.val == 1 && w.val == 0) ||
    lineOK (normal (bv i u) (bv j v) (bv k w)) (pcExcMask qs i j k u v w)

def pcRootTest (i : ℕ) : Bool :=
  let a := (List.range 179).filter (later i)
  let qs := pcQuadsFor i
  a.all fun j => a.all fun k => !(later j k) || pcTcheck qs i j k

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma pcRootPass0 : ∀ z : Fin 30, pcRootTest (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma pcRootPass1 : ∀ z : Fin 30, pcRootTest (30 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma pcRootPass2 : ∀ z : Fin 30, pcRootTest (60 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma pcRootPass3 : ∀ z : Fin 30, pcRootTest (90 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma pcRootPass4 : ∀ z : Fin 30, pcRootTest (120 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma pcRootPass5 : ∀ z : Fin 29, pcRootTest (150 + z.val) = true := by decide +kernel

lemma pcRootPass {i : ℕ} (hi : i < 179) : pcRootTest i = true := by
  by_cases h0 : i < 30
  · have h := pcRootPass0 ⟨i, h0⟩; simpa using h
  by_cases h1 : i < 60
  · have h := pcRootPass1 ⟨i - 30, by omega⟩; rwa [show 30 + (i - 30) = i by omega] at h
  by_cases h2 : i < 90
  · have h := pcRootPass2 ⟨i - 60, by omega⟩; rwa [show 60 + (i - 60) = i by omega] at h
  by_cases h3 : i < 120
  · have h := pcRootPass3 ⟨i - 90, by omega⟩; rwa [show 90 + (i - 90) = i by omega] at h
  by_cases h4 : i < 150
  · have h := pcRootPass4 ⟨i - 120, by omega⟩; rwa [show 120 + (i - 120) = i by omega] at h
  have h := pcRootPass5 ⟨i - 150, by omega⟩; rwa [show 150 + (i - 150) = i by omega] at h

lemma classify_pc_quad {i j k r : ℕ} {u v w : Fin 2}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hr : r ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : validChoice i u) (hv : validChoice j v) (hw : validChoice k w)
    (hpos : u.val = 1 ∨ v.val = 1 ∨ w.val = 1)
    (hout : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    vol (bv i u) (bv j v) (bv k w) (f4 r) ≠ 0 ∨
    (i = 86 ∧ j = 127 ∧ k = 177 ∧ u.val = 0 ∧ v.val = 1 ∧ w.val = 0) ∨
    (i, j, k, u.val, v.val, w.val, r) ∈ pcDepQuads := by
  have p1 := later_ok hi hj ij p
  have p2 := later_ok hi hk (ij.trans jk) q
  have p3 := later_ok hj hk jk s
  have h : pcTcheck (pcQuadsFor i) i j k = true := by
    have ha := pcRootPass (mem_range.mp hi)
    unfold pcRootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj), p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk), p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (choice_mem hu)) v
    (choice_mem hv)) w (choice_mem hw)
  have hnot0 : (u.val == 0 && v.val == 0 && w.val == 0) = false := by
    rcases hpos with h1 | h1 | h1 <;> simp [h1]
  rw [hnot0, Bool.false_or] at e
  rcases Bool.or_eq_true_iff.mp e with htri | hline
  · right; left
    simp only [Bool.and_eq_true, beq_iff_eq] at htri
    exact ⟨htri.1.1.1.1.1, htri.1.1.1.1.2, htri.1.1.1.2, htri.1.1.2, htri.1.2, htri.2⟩
  · by_cases hvol : vol (bv i u) (bv j v) (bv k w) (f4 r) = 0
    · simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hline
      have h0 := zero_bit hr hline.1 hvol
      have hbit : (pcExcMask (pcQuadsFor i) i j k u v w).testBit (pos r) = true := by
        have ht := congrArg (fun z : ℕ => z.testBit (pos r) = true) hline.2
        simp only [Nat.testBit_or, Bool.or_eq_true, h0, true_or] at ht
        exact (Iff.of_eq ht).mp trivial
      rcases pcExcMask_bit hbit with hin | hex
      · exact (hout hin).elim
      · exact Or.inr (Or.inr hex)
    · exact Or.inl hvol

-- Check pc_dep_triple (86, 127, 177, 0, 1, 0): kills slot 1 (127) for EVERY r not in {86,127,13,177}
def pcTripleKillOK : Bool :=
  (List.range 179).all fun r =>
    (r == 86 || r == 127 || r == 13 || r == 177) ||
    canKill (bv 127 1) (f4 86) (f4 177) (f4 r)

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma pcTripleKillOK_ok : pcTripleKillOK = true := by decide +kernel

-- Check all 173 pcDepQuads: either trivial slot-kill on a flag=1 slot, or x-annihilator vol != 0!
def altKillVec (idx : Fin 11) (m : Fin 4) (r : ℕ) : V :=
  fun l => if l = m then killXVec idx r else f4 r l

def altKillBv (idx : Fin 11) (m : Fin 4) (a : ℕ) (u : Fin 2) : V :=
  if u.val = 0 then altKillVec idx m a
  else fun l => altKillVec idx m a l + altKillVec idx m (label a) l

def inSdiff (a x : ℕ) : Bool :=
  (rb (label a)).testBit x && !(rb a).testBit x

def pcQuadKillX (i j k r : ℕ) (u v w : Fin 2) : Bool :=
  (List.finRange 11).any fun idx =>
    let x := killXPt idx
    ((u.val == 1 && inSdiff i x) || (v.val == 1 && inSdiff j x) || (w.val == 1 && inSdiff k x)) &&
    (List.finRange 4).any fun m =>
      vol (altKillBv idx m i u) (altKillBv idx m j v) (altKillBv idx m k w) (altKillVec idx m r) != 0

def pcQuadOK (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (i, j, k, u, v, w, r) := q
  let uf : Fin 2 := if u == 0 then 0 else 1
  let vf : Fin 2 := if v == 0 then 0 else 1
  let wf : Fin 2 := if w == 0 then 0 else 1
  (u == 1 && canKill (bv i uf) (bv j vf) (bv k wf) (f4 r)) ||
  (v == 1 && canKill (bv j vf) (bv i uf) (bv k wf) (f4 r)) ||
  (w == 1 && canKill (bv k wf) (bv i uf) (bv j vf) (f4 r)) ||
  pcQuadKillX i j k r uf vf wf

def checkAllPcQuads : Bool := pcDepQuads.all pcQuadOK

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma checkAllPcQuads_ok : checkAllPcQuads = true := by decide +kernel

noncomputable section
variable {e : ℕ} {m d : ℕ → ℝ}

lemma bconst (h : Scene e m d) {i r : ℕ} (hr : r ∈ bundle i (paired (active e d) i)) :
    score d r = score d i := by
  unfold paired at hr
  split_ifs at hr with h1
  · simp [bundle] at hr
    rcases hr with rfl | rfl
    · rfl
    · exact tied_sub h (fun _ hx => par hx) (h.bal i h1.1) (h.bal _ h1.2.2)
  · simp [bundle] at hr
    rw [hr]

lemma bsum_fn (_h : Scene e m d) {i : ℕ} {u : Fin 2} (hu : validChoice i u)
    (hc : ∀ r ∈ bundle i u, score d r = score d i) (g : ℕ → ℤ) :
    ∑ r ∈ bundle i u, (g r : ℝ) * score d r =
      ((if u.val = 0 then g i else g i + g (label i) : ℤ) : ℝ) * score d i := by
  fin_cases u
  · simp [bundle]
  · have h28 : 28 ≤ i := hu.resolve_left (by decide)
    have hne : i ≠ label i := by have := label_lt i; omega
    simp only [bundle, Nat.one_ne_zero, ↓reduceIte]
    rw [sum_insert (by simp [hne]), sum_singleton,
      hc i (by simp [bundle]), hc (label i) (by simp [bundle])]
    push_cast; ring

lemma bsum (h : Scene e m d) (i : ℕ) (l : Fin 4) :
    ∑ r ∈ bundle i (paired (active e d) i), (f4 r l : ℝ) * score d r =
      (bv i (paired (active e d) i) l : ℝ) * score d i := by
  rw [← bweight (paired_valid (active e d) i) l, sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma outside6 {U : Finset ℕ} (hU : U.card ≤ 6) (e : ℕ) :
    ∃ r ∈ I, r ∉ U ∧ ∀ a ∈ I, a ∉ U → a ≠ r → a ≠ e := by
  by_cases h : e ∈ I ∧ e ∉ U
  · exact ⟨e, h.1, h.2, fun _ _ _ hn => hn⟩
  · have hs : ¬ I ⊆ U := by intro he1; have := card_le_card he1; rw [I, card_range] at this; omega
    obtain ⟨r, hr, hn⟩ := not_subset.mp hs
    exact ⟨r, hr, hn, fun a ha hu _ hae => h ⟨hae ▸ ha, hae ▸ hu⟩⟩

lemma inSdiff_d_zero (h : Scene e m d) {a : ℕ} (ha : a ∈ I)
    (hp : paired (active e d) a = 1) {x : ℕ} (hx : inSdiff a x = true) :
    d x = 0 := by
  have h1 : a ∈ active e d ∧ 28 ≤ a ∧ label a ∈ active e d := by
    unfold paired at hp
    split_ifs at hp with hcond
    · exact hcond
    · exact absurd hp (by decide)
  simp only [inSdiff, Bool.and_eq_true, Bool.not_eq_true'] at hx
  have hxp : x ∈ R (label a) := (bit (parent_in a) x).mp hx.1
  have hxa : x ∉ R a := fun hm => by rw [(bit ha x).mpr hm] at hx; exact Bool.noConfusion hx.2
  exact diff_zero_on_sdiff h (fun _ hy => par hy) (h.bal a h1.1) (h.bal (label a) h1.2.2) hxp hxa

lemma paired_one_mem {A : Finset ℕ} {a : ℕ} (h : (paired A a).val = 1) :
    a ∈ A ∧ 28 ≤ a ∧ label a ∈ A := by
  unfold paired at h
  split_ifs at h with hcond
  · exact hcond
  · exact absurd h (by decide)

lemma pc_clique_zero (h : Scene e m d)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j)
    (hasPC : ∃ a ∈ active e d, 28 ≤ a ∧ label a ∈ active e d) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨W, hW, fam, h3⟩ := (rep_fam (act_in e d) pairs).fill
  obtain ⟨i, hi, j, hj, k, hk, ij, jk, eq⟩ := fam.triangle h3
  let b := paired (active e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z
  have sub : U ⊆ I := union_subset (union_subset (bsub (fam.rows hi) _) (bsub (fam.rows hj) _))
    (bsub (fam.rows hk) _)
  have cov : active e d ⊆ U := by
    intro r hr
    obtain ⟨v, hv, ha⟩ := cover (act_in e d) pairs hr
    have hv' := hW hv
    rw [eq] at hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ ha)
    · exact mem_union_left _ (mem_union_right _ ha)
    · exact mem_union_right _ ha
  have hpos : (b i).val = 1 ∨ (b j).val = 1 ∨ (b k).val = 1 := by
    obtain ⟨a, haA, ha28, hlabA⟩ := hasPC
    obtain ⟨v, hv, hba⟩ := cover (act_in e d) pairs haA
    have hv' := hW hv
    rw [eq] at hv'
    have hlab_eq : label v = label a := (bgroup hba).symm
    have hv28 : 28 ≤ v := by
      by_contra hlt
      have : a = v := by
        have hvA : v ∈ active e d := (mem_filter.mp hv).1
        have hle := (mem_filter.mp hv).2 a haA hlab_eq.symm
        omega
      omega
    have hbv : (b v).val = 1 := by
      have hvA : v ∈ active e d := (mem_filter.mp hv).1
      have hvlab : label v ∈ active e d := hlab_eq ▸ hlabA
      unfold b paired
      simp [hvA, hv28, hvlab]
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact Or.inl hbv
    · exact Or.inr (Or.inl hbv)
    · exact Or.inr (Or.inr hbv)
  have size : U.card ≤ 6 :=
    (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (bsize ..) (bsize ..))) (bsize ..))
  obtain ⟨r, hr, out, only⟩ := outside6 size e
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hne : a ≠ r) : score d a = 0 :=
    by_contra fun hz => hu (cov (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hu hne, ha⟩, hz⟩))
  have xy : Disjoint X Y := bdisj ij _ _
  have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr ⟨bdisj (ij.trans jk) _ _, bdisj jk _ _⟩
  have hEq (l : Fin 4) :
      (bv i (b i) l : ℝ) * score d i + (bv j (b j) l : ℝ) * score d j +
      (bv k (b k) l : ℝ) * score d k + (f4 r l : ℝ) * score d r = 0 := by
    have ht : ∑ a ∈ insert r U, (f4 a l : ℝ) * score d a = 0 := by
      rw [sum_subset (insert_subset hr sub) (by
        intro a ha hn
        rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e1 => hn (mem_insert.mpr (.inl e1))),
          mul_zero])]
      exact annihilate4 d l
    rw [sum_insert out, sum_union yz, sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bsum h, bsum h, bsum h] at ht
    linarith only [ht]
  have finish_all (h0 : score d i = 0 ∧ score d j = 0 ∧ score d k = 0 ∧ score d r = 0) :
      ∀ x ∈ D, d x = 0 := by
    apply from_zero
    intro a ha
    by_cases hq : a ∈ U
    · rcases mem_union.mp hq with hu | hu
      · rcases mem_union.mp hu with hf | hf
        · exact (bconst h hf).trans h0.1
        · exact (bconst h hf).trans h0.2.1
      · exact (bconst h hu).trans h0.2.2.1
    rcases eq_or_ne a r with rfl | ne
    · exact h0.2.2.2
    exact off a ha hq ne
  rcases classify_pc_quad (fam.rows hi) (fam.rows hj) (fam.rows hk) hr ij jk
      (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk)
      (paired_valid _ i) (paired_valid _ j) (paired_valid _ k) hpos out with hvol | htri | hquad
  · exact finish_all (independent hvol hEq)
  · obtain ⟨rfl, rfl, rfl, hbi, hbj, hbk⟩ := htri
    have hbi0 : b 86 = 0 := Fin.ext hbi
    have hbj1 : b 127 = 1 := Fin.ext hbj
    have hbk0 : b 177 = 0 := Fin.ext hbk
    have h127_nz : score d 127 ≠ 0 := (mem_filter.mp (paired_one_mem hbj).1).2
    have hnot : r ≠ 86 ∧ r ≠ 127 ∧ r ≠ 13 ∧ r ≠ 177 := by
      have h1 : 86 ∈ U := mem_union_left _ (mem_union_left _ (by simp [X, hbi0, bundle]))
      have h2 : 127 ∈ U := mem_union_left _ (mem_union_right _ (by simp [Y, hbj1, bundle]))
      have h3 : 13 ∈ U := mem_union_left _ (mem_union_right _ (by
        have hl : label 127 = 13 := by decide +kernel
        simp [Y, hbj1, bundle, hl]))
      have h4 : 177 ∈ U := mem_union_right _ (by simp [Z, hbk0, bundle])
      exact ⟨fun he => out (he ▸ h1), fun he => out (he ▸ h2), fun he => out (he ▸ h3), fun he => out (he ▸ h4)⟩
    have hchk := List.all_eq_true.mp pcTripleKillOK_ok r (List.mem_range.mpr (mem_range.mp hr))
    rw [beq_false_of_ne hnot.1, beq_false_of_ne hnot.2.1, beq_false_of_ne hnot.2.2.1,
      beq_false_of_ne hnot.2.2.2] at hchk
    simp only [Bool.or_false, Bool.false_or] at hchk
    obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hchk
    have hEq' : equation (f4 86) (bv 127 1) (f4 177) (f4 r)
        (score d 86) (score d 127) (score d 177) (score d r) := by
      intro l; simpa [hbi0, hbj1, hbk0, bv] using hEq l
    exact absurd (kill1_of_u hEq' hu1 hu2 hu3 hub) h127_nz
  · have hchk := List.all_eq_true.mp checkAllPcQuads_ok _ hquad
    dsimp only [pcQuadOK] at hchk
    have huf : (if (paired (active e d) i).val == 0 then (0 : Fin 2) else 1) = b i := by
      change (if (b i).val == 0 then (0 : Fin 2) else 1) = b i
      rcases hb : b i with ⟨u, hu⟩; interval_cases u <;> rfl
    have hvf : (if (paired (active e d) j).val == 0 then (0 : Fin 2) else 1) = b j := by
      change (if (b j).val == 0 then (0 : Fin 2) else 1) = b j
      rcases hb : b j with ⟨u, hu⟩; interval_cases u <;> rfl
    have hwf : (if (paired (active e d) k).val == 0 then (0 : Fin 2) else 1) = b k := by
      change (if (b k).val == 0 then (0 : Fin 2) else 1) = b k
      rcases hb : b k with ⟨u, hu⟩; interval_cases u <;> rfl
    rw [huf, hvf, hwf] at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with (((⟨h1, hk1⟩ | ⟨h2, hk2⟩) | ⟨h3, hk3⟩) | hxk)
    · obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hk1
      exact absurd (kill0_of_u hEq hu1 hu2 hu3 hub) (mem_filter.mp (paired_one_mem h1).1).2
    · obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hk2
      exact absurd (kill1_of_u hEq hu1 hu2 hu3 hub) (mem_filter.mp (paired_one_mem h2).1).2
    · obtain ⟨u, hu1, hu2, hu3, hub⟩ := canKill_ok hk3
      exact absurd (kill2_of_u hEq hu1 hu2 hu3 hub) (mem_filter.mp (paired_one_mem h3).1).2
    · obtain ⟨idx, _, hidx⟩ := List.any_eq_true.mp hxk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hidx
      obtain ⟨hsdiff, hm_ex⟩ := hidx
      have hdx0 : d (killXPt idx) = 0 := by
        rcases hsdiff with (⟨h1, hs1⟩ | ⟨h2, hs2⟩) | ⟨h3, hs3⟩
        · exact inSdiff_d_zero h (fam.rows hi) (Fin.ext h1) hs1
        · exact inSdiff_d_zero h (fam.rows hj) (Fin.ext h2) hs2
        · exact inSdiff_d_zero h (fam.rows hk) (Fin.ext h3) hs3
      obtain ⟨m0, _, hvol⟩ := List.any_eq_true.mp hm_ex
      have hvol' := bne_iff_ne.mp hvol
      have hAltEq : equation (altKillBv idx m0 i (b i)) (altKillBv idx m0 j (b j))
          (altKillBv idx m0 k (b k)) (altKillVec idx m0 r)
          (score d i) (score d j) (score d k) (score d r) := by
        intro l
        by_cases hlm : l = m0
        · subst hlm
          have ht : ∑ a ∈ insert r U, (killXVec idx a : ℝ) * score d a = 0 := by
            rw [sum_subset (insert_subset hr sub) (by
              intro a ha hn
              rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e1 => hn (mem_insert.mpr (.inl e1))),
                mul_zero])]
            rw [killX_eq d idx, hdx0, mul_zero]
          rw [sum_insert out, sum_union yz, sum_union xy] at ht
          have hs1 := bsum_fn h (paired_valid _ i) (fun _ hr' => bconst h hr') (killXVec idx)
          have hs2 := bsum_fn h (paired_valid _ j) (fun _ hr' => bconst h hr') (killXVec idx)
          have hs3 := bsum_fn h (paired_valid _ k) (fun _ hr' => bconst h hr') (killXVec idx)
          have heq1 : (altKillBv idx l i (b i) l : ℝ) =
              ((if (b i).val = 0 then killXVec idx i else killXVec idx i + killXVec idx (label i) : ℤ) : ℝ) := by
            unfold altKillBv altKillVec; split_ifs <;> simp
          have heq2 : (altKillBv idx l j (b j) l : ℝ) =
              ((if (b j).val = 0 then killXVec idx j else killXVec idx j + killXVec idx (label j) : ℤ) : ℝ) := by
            unfold altKillBv altKillVec; split_ifs <;> simp
          have heq3 : (altKillBv idx l k (b k) l : ℝ) =
              ((if (b k).val = 0 then killXVec idx k else killXVec idx k + killXVec idx (label k) : ℤ) : ℝ) := by
            unfold altKillBv altKillVec; split_ifs <;> simp
          have heqr : (altKillVec idx l r l : ℝ) = (killXVec idx r : ℝ) := by
            simp [altKillVec]
          rw [heq1, heq2, heq3, heqr]
          unfold X Y Z b at ht
          rw [hs1, hs2, hs3] at ht
          linarith only [ht]
        · have heq1 : altKillBv idx m0 i (b i) l = bv i (b i) l := by
            unfold altKillBv altKillVec bv; split_ifs <;> simp [hlm]
          have heq2 : altKillBv idx m0 j (b j) l = bv j (b j) l := by
            unfold altKillBv altKillVec bv; split_ifs <;> simp [hlm]
          have heq3 : altKillBv idx m0 k (b k) l = bv k (b k) l := by
            unfold altKillBv altKillVec bv; split_ifs <;> simp [hlm]
          have heqr : altKillVec idx m0 r l = f4 r l := by simp [altKillVec, hlm]
          rw [heq1, heq2, heq3, heqr]
          exact hEq l
      exact finish_all (independent hvol' hAltEq)

end

end OF01Proof
