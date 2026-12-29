import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Coordinates

section
/- Finite certificates for the 56-weight diagram. A representative is selected
   for each of the 72 directions not meeting the two distinguished columns,
   followed by six diagonal slots and 54 entries of those columns.
   For each off-diagonal position, the row of packed bytes selects either
   an auxiliary weight, or a representative with the same displacement.
   A slot uses two six-bit indices. The checks below compare every packed
   weight coordinate and every two-bit inner product code with the original
   data before using the table to test the diagram. -/
namespace CPMS

def upperSlot (n : ℕ) : I × I :=
  let v := 0x6c06806406005c05805405004c04804404003c03803403002c02802402001c01801401000c00800407377777b77f78378778b78f79379779b79f7a37a77ab7af7b37b77bb7bf7c37c77cb7cf7d37d77db765945138e34d2490824814414013c13423413023012c32c22c12852842832822812412022011c31c21c118418318218114a14414314214110a1061051031021010cb0ca0c70c60c50c40c20c108d08c08b08a08808708608508408308105205105004f04d04c04b04a049048047046045044043042 >>> (12*n)
  (⟨(v >>> 6) % 64 % 56, Nat.mod_lt _ (by decide)⟩, ⟨v % 64 % 56, Nat.mod_lt _ (by decide)⟩)

private def upperRow (i : I) : ℕ :=
  match i.val with
  | 0 => 0x1c25201f1e1d1e1d1d1d1c1c1c1c1d1c1c1c1c1c1c1c1c1c1c1c1c1d6867666564636261605f5e5d5c5b5a595857565554535251504f4e00
  | 1 => 0x250e16151413141313130e0e0e0e680e0e0e0e67666564636261605b130e0e0e0e0e0e0e0e0f0e0d0c130b0a090807060504030201000069
  | 2 => 0x20160911100f100f0f68090909090f676665630909095f095e5d5c560f0909090f090e0d0c09090909071a1918170f16151413121100106a
  | 3 => 0x1f1511080d0c0d0c680c080867660c0808646208085f085e085a59550c08080f080e080b0a08081a190608082221160c201f1e1d001c1b6b
  | 4 => 0x1e14100d070b0d680b0b076707650b07640761075f07075d5a0758540b070f07070d0b0709071a0718050722072815200b2726002524236c
  | 5 => 0x1d130f0c0b06680c0b0b066665060b640606605f0606065c595806530b0f0606060c0a090606191806042206062d141f270b002c2b2a296d
  | 6 => 0x1e14100d0d68050a0a0a670505630a05626105055e5d5a05050557520a050e0d0b050505081a0505170305212805131e26000a31302f2e6e
  | 7 => 0x1d130f0c680c0a040a0a660463040a620460045e045c5904045704510a0e040c0a04040804190417040221042d04121d002c310a3433326f
  | 8 => 0x1d130f680b0b0a0a030a656303030a616003035d5c035803570303500a0d0c0309030803031817030301282d03031100252b30340a363570
  | 9 => 0x1d13680c0b0b0a0a0a02646261600a020202025a595802570202024f0a0b0a0902080202022221282d0002020202001c242a2f33360a3771
  | 10 => 0x1c0e0908070667666564060807065f0706065b0706060656555453060f07060606070605040616151406201f2700060606073c3b3a393872
  | 11 => 0x1c0e0908676605046362080405045e05045b040504565504045251040e050407060404030216041312041e1d003104043c3b04053f3e3d73
  | 12 => 0x1c0e0967076505630361070503035d055b03030556035403520350030d0507030503030301151303110326002530033c033a033f05414074
  | 13 => 0x1c0e0966650663040360060403035c5b0403035604035303515003030c07040304030201031412110303002c2b34033b3a033f0304434275
  | 14 => 0x1d680f0c0b0b0a0a0a0a5f5e5d5c015a59585701010101010101014e0a1a1918221721282d010101010001010101101b23292e3235370a76
  | 15 => 0x1c0e67080764056261020705055b5a02020202055554025202024f020b0506050203020200201e260002021c242f3c020239023e41054477
  | 16 => 0x1c0e660864066204600206045b0459020202025504530251024f02020a06040402020200021f1d002c021c022a333b0239023e0243044578
  | 17 => 0x1c0e6564070661600302065b0303580202020254530302504f0202020905040302010002022700252b02242a02363a390202414302034679
  | 18 => 0x1c0e63626160050403025b04030357020202025251504f030202020208030201000302020200313034022f3336023f3e414302020203477a
  | 19 => 0x1c670908075f055e5d5a070505560105555452010101010101014e011a05161520131e2600010101103c011b232e01010138013d4044057b
  | 20 => 0x1c6609085f065e045c590604560401550453510101010101014e0101191604141f121d002c010110013b1b012932010138013d014245047c
  | 21 => 0x1c65095f07065d5c035806560303015453035001010101014e01010118151403271100252b011001013a232901350138010140420146037d
  | 22 => 0x1c645f0807065a59580206555453010202024f010101014e0101010122201f2702001c242a011b232939010101373801010144454601027e
  | 23 => 0x1c63095e5d5c050403575604030301525150030101014e0101010101171312110003313034100101013f2e323501013d404201010147037f
  | 24 => 0x1c625e085a5905045702550452510102024f0201014e010101010101211e1d001c31022f331b012e323e010137013d014445010147010280
  | 25 => 0x1c615d5a0758055703025452035001024f0202014e010101010101012826002524302f0236232e0135410137010140440146014701010281
  | 26 => 0x1c605c5958065704030253515003014f0202024e01010101010101012d002c2b2a3433360229323501433701010142454601470101010282
  | 27 => 0x1d5b565554535251504f060403034e02020202010101010101010101003c3b3a393f3e4143383d4042024445464701010101010101010283
  | 28 => 0x68130f0c0b0b0a0a0a0a0f0e0d0c0a0b0a09081a1918221721282d000000000000000000000000000069000000006a6b6c6d6e6f7071760a
  | 29 => 0x670e0908070f050e0d0b070505071a0506050305161520131e26003c0000000000000000690000006a00006b6c6e00000072007374777b05
  | 30 => 0x660e09080f060e040c0a0604070419060404021604141f121d002c3b00000000000000690000006a00006b006d6f00007200730075787c04
  | 31 => 0x650e090f07060d0c0309060703031805040301151403271100252b3a000000000000690000006a0000006c6d007000720000747500797d03
  | 32 => 0x640e0f0807060b0a0902060605042202020200201f2702001c242a39000000000069000000006b6c6d000000007172000000777879007e02
  | 33 => 0x630e090e0d0c0504030807040303170302010313121100033130343f0000000069000000006a000000006e6f7000007374750000007a7f03
  | 34 => 0x620e0e080b0a050408020604030221020200021e1d001c31022f333e0000006900000000006b006e6f00000071007300777800007a008002
  | 35 => 0x610e0d0b07090508030205030301280200020226002524302f0236410000690000000000006c6e0070000071000074770079007a00008102
  | 36 => 0x600e0c0a090608040302040201032d00020202002c2b2a34333602430069000000000000006d6f70000071000000757879007a0000008202
  | 37 => 0x5f0f090807061a1918220616151401201f270001010101101b23293800000000006a6b6c6d000000007200000076000000007b7c7d7e0001
  | 38 => 0x5e0e09081a190504172116041312011e1d00310101101b01012e323d0000006a6b00006e6f00000000730000760000007b7c00007f800001
  | 39 => 0x5d0d091a07180517032815130311012600253001100123012e01354000006a006c006e0070000000007400760000007b007d007f00810001
  | 40 => 0x5c0c091918061704032d1412110301002c2b34100101290132350142006a00006d006f7000000000007576000000007c7d007f0000820001
  | 41 => 0x5b1307060504030201000604030300020202023c3b3a393f3e41430269000000000000000072737475007778797a00000000000000008302
  | 42 => 0x5a0b1a08072205212802201e260001021c242f011b23012e0101374400006b6c006e0000710000007677000000007b00007e008081000001
  | 43 => 0x590a1908220621042d021f1d002c011c022a331b0129013201370145006b006d006f0071000000760078000000007c007e00800082000001
  | 44 => 0x580918220706282d03022700252b01242a0236232901013537010146006c6d0000707100000076000079000000007d7e0000818200000001
  | 45 => 0x57081721282d0504030200313034012f3336022e3235370101010147006e6f707100000000760000007a000000007f808182000000000001
  | 46 => 0x56070f1615141312110006040303103c3b3a3f01010138013d4042016a000000720073747500000000007b7c7d7f00000000000000830001
  | 47 => 0x5506160c201f1e1d001c06043c3b1b0202393e010138013d014445016b000072007300777800007b7c0000007e8000000000000083000001
  | 48 => 0x540515200b2726002524063c033a23023902410138010140440146016c0072000074770079007b007d00007e008100000000008300000001
  | 49 => 0x5304141f270b002c2b2a073b3a0329390202433801010142454601016d7200000075787900007c7d00007e00008200000000830000000001
  | 50 => 0x5203131e26000a31302f3c04033f2e023e4102013d404401010147016e007374770000007a7b00007f000080810000000083000000000001
  | 51 => 0x5102121d002c310a34333b053f03323e0243023d01424501014701016f7300757800007a007c007f00008000820000008300000000000001
  | 52 => 0x50011100252b30340a363a3f050435414302024042014601470101017074750079007a00007d7f0000008182000000830000000000000001
  | 53 => 0x4f00001c242a2f33360a393e4143370504030344454601470101010171777879007a0000007e808182000000000083000000000000000001
  | 54 => 0x4e00101b23292e323537383d40420a44454647050403020302020202767b7c7d7e7f80818200000000830000000000000000000000000002
  | _ => 0x696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182830a050403020302020201010101020101010101010101010101010201

def upperMark (i j : I) : Fin 132 :=
  ⟨(upperRow i >>> (8 * j.val)) % 256 % 132, Nat.mod_lt _ (by decide)⟩

theorem upperSlot_spec (n : Fin 132) :
    n.val < 78 ∨ (upperSlot n.val).2 = 0 ∨ (upperSlot n.val).2 = 55 := by
  revert n
  decide +kernel

def upperWeight (i : I) (t : Fin 8) : ℤ :=
  (↑((0x4242222242222224333333333331133333313133333311333331331333331313333331133331111342222242422224224222422242242222244222224220222242220222422220224222220233313331333313313333313133311131333333113331131133313111333311114222222024222224331133333313133333133133331111333313331333111313331131133313111324222242242224222422422224242222420222222420222224220222242220222422220233133331331113313311313133131131331133113313131133133111331111112422222024022222 >>> (4*(8*i.val+t.val))) % 16) : ℤ) - 2

set_option maxHeartbeats 2000000 in
lemma upperWeight_val (i : I) : upperWeight i = canonical i := by
  funext t
  revert i t
  decide +kernel

def upperBilin (x y : H) : ℤ :=
  x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + (x 3 * y 3 + (x 4 * y 4 +
  (x 5 * y 5 + (x 6 * y 6 + x 7 * y 7))))))

abbrev upperSlowDot (i j : I) := upperBilin (upperWeight i) (upperWeight j)

theorem upperSlowDot_val (i j : I) : upperSlowDot i j = dot (canonical i) (canonical j) := by
  simp [upperSlowDot, upperWeight_val, upperBilin, dot, Fin.sum_univ_succ]

def upperScore (i j : I) : ℤ :=
  (↑((0xeaaaaaaaaaaaaa55555555555554baaaaaa6a95555aaaa9565555551aeaa9aa956a655aa656a95595545abaa6a5a969995a999695a565515aae9a99a666965a6966659959455aab6a969a5a9599a95a596956155aa9ea69a5a56a5a56a5a59654955aa6ba66999969999699996651655a9aae5a969666996669695a45595a6aab55aa959a9959a955aa15565aaa55ea6a6a9566a9565654aa555aa5a5ba69a9696696959651a5a55a9999ae66a666666665664599995a9669ab5a9a65a5a6595a15966959aaaa55d56aaa995556a8aa55559a6996a97aa59a6659a5529569965a6666a66e9999a59999466566665a5a5a9a6b9696a5696916595a5a5a55aa6a6ad56aa556a8565655aa59a995a9a57aaa665552a595a99599a665a6996ea9a595469965a665999a599a966ba6a5651669599a59996a5695aa6adaa5585655a96a569995a96a95aa7aa55255a95695a99965a665a9a9aea5459595a665a699599a59a6a6aba51565659a599a99566a569a9aaae45559596a566a995555aa6aaaaab155555655aaaa96aaaa559555554eaaaaa9aa555566a995a96565551baaa6a695a99566a665a65959545aea9a9a65a665669a599a5656515aba6a6a599a59666a56956a55855aadaa56a96a566695a96a5595255aa7a9aa5695a96665a6656994595a9ae996a665a666599a596691565a6ab9669a599a66566a565a855599aaad5a6a566a65aa5595952a955aa957a9a9aa55a5a5a5659469695a9696e9a6a5a5a59999599166665a6666b99a9999a5966956855a6599a65aad6a9669a65555aa2a955566aaa95755aaaa65699654a5659a5a59a6a5ea6996a566665199599999999a99ba6666a55a5a4596569699696a69ae5a5aa555aa1595956a9956a9a9ab55aaa59554aa556a6566a656aa55eaa9a56551a569699966999696a5baa6a55945996666966669666699ae9aa55615965a5a95a5a95a5a69ab6aa554956965a56a6656a5a696a9eaa5516566599969a596999a66a6baa545595a569666a566696a5a9aaea51556556a959aa559a956aa6aaba4555555956aaaa55556a9aaaaaae15555555555555aaaaaaaaaaaaab >>> (2*(56*i.val+j.val))) % 4) : ℤ) * 4 - 4

abbrev upperDot := upperScore


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
theorem upperDot_val (i j : I) : upperDot i j = dot (canonical i) (canonical j) := by
  rw [← upperSlowDot_val]
  revert j
  fin_cases i <;> decide +kernel

abbrev upperSquare (i j p q : I) : Prop :=
  upperDot i j = 4 ∧ upperDot p q = 4 ∧
  upperDot i p = 4 ∧ upperDot j q = 4 ∧
  upperDot i q = 0 ∧ upperDot j p = 0

abbrev upperCover (i j p q : I) : Prop :=
  (i = p ∧ j = q) ∨ (i = q.rev ∧ j = p.rev) ∨ upperSquare i j p q

abbrev upperWitness (i j t : I) : Prop :=
  upperDot i j ≤ 0 ∧ upperDot j t = 4 ∧ upperDot i t = 0

abbrev upperTest (i j : I) : Prop :=
  i = j ∨ upperWitness i j ⟨(upperMark i j).val % 56, Nat.mod_lt _ (by decide)⟩ ∨
    upperCover i j (upperSlot (upperMark i j).val).1 (upperSlot (upperMark i j).val).2

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem upper_grid (i j : I) : upperTest i j := by
  revert j
  fin_cases i <;> decide +kernel

end CPMS
end

section
/- Geometric facts for the commutator and the rectangle tests. -/
namespace CPMS

lemma upper_positive {x : H} (h : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! ht
    exact h (funext ht)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma upper_eq_of_norm {x y : H} (h : dot (x-y) (x-y) = 0) : x = y := by
  by_contra hn
  exact (upper_positive (sub_ne_zero.mpr hn)).ne' h

lemma upper_bound {r s : H} (hr : levi r) (hs : levi s) (hne : r + s ≠ 0) :
    -4 ≤ dot r s := by
  have hd := dot_dvd (lattice_of_rt hr.1) (lattice_of_rt hs.1)
  have hp := upper_positive hne
  rw [dot_add_self, hr.1.1, hs.1.1] at hp
  omega

lemma upper_levi_add {r s : H} (hr : levi r) (hs : levi s)
    (h : dot r s = -4) : levi (r + s) := by
  refine ⟨lattice_rt (lattice_add (lattice_of_rt hr.1) (lattice_of_rt hs.1)) ?_, ?_⟩
  · rw [dot_add_self, hr.1.1, hs.1.1, h]
    decide
  · have := hr.2
    have := hs.2
    simp only [Pi.add_apply]
    omega

lemma upper_balance {x y r s : H} (hx : rt x) (hy : rt y)
    (hr : levi r) (hs : levi s) (he : y = x + (r+s)) :
    dot r x + dot s x = -8 - dot r s := by
  have hy' := hy.1
  rw [he, dot_add_self, dot_add_self, hx.1, hr.1.1, hs.1.1, dot_add,
    dot_comm x r, dot_comm x s] at hy'
  omega

lemma upper_parallelogram {a b c d : H} (ha : rt a) (hb : rt b) (hc : rt c) (hd : rt d)
    (hab : dot a b = 4) (hcd : dot c d = 4) (hac : dot a c = 4)
    (hbd : dot b d = 4) (had : dot a d = 0) (hbc : dot b c = 0) :
    a - b = c - d := by
  apply upper_eq_of_norm
  rw [dot_sub_self, dot_sub_self, dot_sub_self, ha.1, hb.1, hc.1, hd.1, hab, hcd,
    dot_sub, dot_comm (a-b) c, dot_sub, dot_comm (a-b) d, dot_sub, dot_comm c a,
    dot_comm c b, dot_comm d a, dot_comm d b, hac, hbc, had, hbd]
  decide

end CPMS
end

section
/- In each root matrix each row and each column has at most one nonzero entry.
   We use vanishing away from the diagonal and root displacements, and
   equality along each fixed root displacement. -/
noncomputable section
namespace CPMS

def upperN (k : Type) [Field k] (r : H) : M k :=
  Matrix.of fun i j => if canonical i = canonical j + r then 1 else 0

variable {k : Type} [Field k]

structure UpperGood (Y : M k) : Prop where
  van : ∀ i j : I, i ≠ j → ¬levi (canonical i - canonical j) → Y i j = 0
  equ : ∀ i j p q : I, levi (canonical i - canonical j) →
    canonical i - canonical j = canonical p - canonical q → Y i j = Y p q

def UpperNormal (Y : M k) : Prop :=
  ∀ r : H, levi r → UpperGood (Y * upperN k r + upperN k r * Y)

theorem upperN_apply (r : H) (i j : I) :
    upperN k r i j = if canonical i = canonical j + r then 1 else 0 := rfl

theorem upperMulN (Y : M k) (r : H) (i : I) {j l : I}
    (hl : canonical l = canonical j + r) : (Y * upperN k r) i j = Y i l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [upperN_apply, ite_eq_left hl, mul_one]
  · intro b _ hb
    rw [upperN_apply, ite_eq_right (fun h => hb (canonical_injective (h.trans hl.symm))), mul_zero]
  · simp

theorem upperNMul (Y : M k) (r : H) {i l : I} (j : I)
    (hl : canonical i = canonical l + r) : (upperN k r * Y) i j = Y l j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [upperN_apply, ite_eq_left hl, one_mul]
  · intro b _ hb
    have hn : canonical i ≠ canonical b + r := fun h =>
      hb (canonical_injective (add_right_cancel (h.symm.trans hl)))
    rw [upperN_apply, ite_eq_right hn, zero_mul]
  · simp

theorem upperMulN_zero (Y : M k) (r : H) (i j : I)
    (h : ∀ l, canonical l ≠ canonical j + r) : (Y * upperN k r) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun b _ => by rw [upperN_apply, ite_eq_right (h b), mul_zero]

theorem upperNMul_zero (Y : M k) (r : H) (i j : I)
    (h : ∀ l, canonical i ≠ canonical l + r) : (upperN k r * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun b _ => by rw [upperN_apply, ite_eq_right (h b), zero_mul]

theorem upperN_good {r : H} (hr : levi r) : UpperGood (upperN k r) := by
  constructor
  · intro i j _ h
    have hn : canonical i ≠ canonical j + r := by
      intro he
      apply h
      rwa [he, add_sub_cancel_left]
    rw [upperN_apply, ite_eq_right hn]
  · intro i j p q _ h
    simp only [upperN_apply, add_comm (canonical j), add_comm (canonical q),
      ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add, h]

theorem upper_X (r : H) (s : k) : X k canonical r s = 1 + s • upperN k r := by
  unfold X
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, upperN_apply]
  split <;> simp

end CPMS
end
end

section
/- Matrix products along two root displacements. For a fixed displacement
   the intermediate weight, if present, is unique. -/
noncomputable section
namespace CPMS

def upperD (k : Type) [Field k] (r : H) : M k :=
  Matrix.diagonal fun i => if dot r (canonical i) = 0 then 0 else 1

variable {k : Type} [Field k]

lemma upperD_good (r : H) : UpperGood (upperD k r) := by
  have hn : ∀ i j : I, levi (canonical i - canonical j) → i ≠ j := by
    intro i j h e
    subst j
    have ht := (levi_sub_iff i i).mp h
    rw [(canonical_weight i).1.1] at ht
    contradiction
  constructor
  · intro i j h _
    exact Matrix.diagonal_apply_ne _ h
  · intro i j p q h hh
    have hp : levi (canonical p - canonical q) := hh ▸ h
    rw [upperD, Matrix.diagonal_apply_ne _ (hn i j h), Matrix.diagonal_apply_ne _ (hn p q hp)]

lemma upperNN (r : H) {s : H} (hs : levi s) (i j : I) :
    (upperN k r * upperN k s) i j =
      if canonical i = canonical j + (r+s) ∧ dot s (canonical j) = -4 then 1 else 0 := by
  by_cases hd : dot s (canonical j) = -4
  · obtain ⟨l, hl⟩ := (shift_iff hs j).mpr hd
    rw [upperMulN _ _ _ hl, upperN_apply, hl, add_assoc, add_comm s r]
    simp only [hd, and_true]
  · rw [upperMulN_zero, ite_eq_right (fun h => hd h.2)]
    exact fun l hl => hd ((shifted_dot hs hl).2)

lemma upperNNN {r s : H} (hr : levi r) (hs : levi s) :
    upperN k r * upperN k s * upperN k r =
      if r + s = 0 then upperN k r else 0 := by
  ext i j
  by_cases hd : dot r (canonical j) = -4
  · obtain ⟨l, hl⟩ := (shift_iff hr j).mpr hd
    rw [upperMulN _ _ _ hl, upperNN _ hs]
    have hrl := (shifted_dot hr hl).1
    by_cases he : r + s = 0
    · have hs' : s = -r := eq_neg_of_add_eq_zero_right he
      have hsl : dot s (canonical l) = -4 := by
        rw [hs', dot_comm, dot_neg, dot_comm, hrl]
      rw [ite_eq_left he, upperN_apply, ← hl, he, add_zero]
      simp only [hsl, and_true]
    · have hi : canonical i ≠ canonical l + (r+s) := by
        intro ht
        have hp := canonical_pairing hr i
        rw [ht, dot_add, dot_add, hrl, hr.1.1] at hp
        have hb := upper_bound hr hs he
        omega
      rw [ite_eq_right he, ite_eq_right (fun h => hi h.1), Matrix.zero_apply]
  · have hn : ∀ t, canonical t ≠ canonical j + r :=
      fun _ h => hd (shifted_dot hr h).2
    rw [upperMulN_zero _ _ _ _ hn]
    split
    · rw [upperN_apply, ite_eq_right (hn i)]
    · rfl

lemma upperCommOpp {r s : H} (hr : levi r) (hs : levi s) (he : r+s=0) :
    upperN k r * upperN k s + upperN k s * upperN k r = upperD k r := by
  ext i j
  have hs' : s = -r := eq_neg_of_add_eq_zero_right he
  have hd : dot s (canonical j) = -dot r (canonical j) := by
    rw [hs', dot_comm, dot_neg, dot_comm]
  rw [Matrix.add_apply, upperNN _ hs, upperNN _ hr, add_comm s r, he, add_zero, hd, upperD]
  by_cases hij : i = j
  · subst i
    rw [Matrix.diagonal_apply_eq]
    rcases canonical_pairing hr j with h|h|h <;> norm_num [h]
  · have hne : canonical i ≠ canonical j := canonical_injective.ne hij
    simp only [hne, false_and, ite_false, zero_add, Matrix.diagonal_apply_ne _ hij]

variable [CharP k 2]

lemma upperComm {r s : H} (hr : levi r) (hs : levi s) (he : r+s ≠ 0) :
    upperN k r * upperN k s + upperN k s * upperN k r =
      if dot r s = -4 then upperN k (r+s) else 0 := by
  ext i j
  rw [Matrix.add_apply, upperNN _ hs, upperNN _ hr, add_comm s r]
  by_cases h : canonical i = canonical j + (r+s)
  · have hd := upper_balance (canonical_weight j).1 (canonical_weight i).1 hr hs h
    have hb := upper_bound hr hs he
    have hm := dot_dvd (lattice_of_rt hr.1) (lattice_of_rt hs.1)
    have hj := canonical_pairing hr j
    have hk := canonical_pairing hs j
    rcases (show (dot r s = -4 ∧ dot r (canonical j) = -4 ∧ dot s (canonical j) = 0) ∨
        (dot r s = -4 ∧ dot r (canonical j) = 0 ∧ dot s (canonical j) = -4) ∨
        (dot r s = 0 ∧ dot r (canonical j) = -4 ∧ dot s (canonical j) = -4) by omega) with
        ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
      norm_num [h, h₁, h₂, h₃, upperN_apply, CharTwo.add_self_eq_zero]
  · simp only [h, false_and, ite_false, zero_add]
    split
    · rw [upperN_apply, ite_eq_right h]
    · rfl

lemma upperDiagComm {r s : H} (hs : levi s) :
    upperN k r * upperD k s + upperD k s * upperN k r =
      (if dot s r = -4 ∨ dot s r = 4 then (1 : k) else 0) • upperN k r := by
  ext i j
  rw [Matrix.add_apply, upperD, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, upperN_apply]
  by_cases h : canonical i = canonical j + r
  · rw [ite_eq_left h, one_mul, mul_one, mul_one]
    have he : dot s (canonical i) = dot s (canonical j) + dot s r := by
      rw [h, dot_add]
    rcases canonical_pairing hs i with hi|hi|hi <;>
      rcases canonical_pairing hs j with hj|hj|hj <;>
        rw [hi, hj] at he ⊢ <;>
        have hd : dot s r = _ := (eq_sub_of_add_eq' he.symm) <;>
        norm_num [hd, CharTwo.add_self_eq_zero]
  · rw [ite_eq_right h, zero_mul, mul_zero, mul_zero, zero_add]

omit [CharP k 2] in
lemma upperDiagTriple {r s : H} (hr : levi r) :
    upperN k r * upperD k s * upperN k r = 0 := by
  ext i j
  by_cases hd : dot r (canonical j) = -4
  · obtain ⟨l, hl⟩ := (shift_iff hr j).mpr hd
    have hne : canonical i ≠ canonical l + r := by
      intro ht
      have hu := (shifted_dot hr ht).2
      have hv := (shifted_dot hr hl).1
      omega
    rw [upperMulN _ _ _ hl, upperD, Matrix.mul_diagonal, upperN_apply,
      ite_eq_right hne, zero_mul, Matrix.zero_apply]
  · rw [upperMulN_zero, Matrix.zero_apply]
    exact fun _ h => hd (shifted_dot hr h).2

end CPMS
end
end

section
/- A zero inner product gives a slot on which each commutator vanishes.
   Reading that slot either eliminates a single entry or compares two
   parallel edges of a rectangle. On root slots a commutator compares
   sums of two diagonal entries instead. -/
noncomputable section
namespace CPMS

lemma upperSquare_eq {i j p q : I} (h : upperSquare i j p q) :
    canonical i - canonical j = canonical p - canonical q := by
  simp only [upperSquare, upperDot_val] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact upper_parallelogram (canonical_weight i).1 (canonical_weight j).1
    (canonical_weight p).1 (canonical_weight q).1 h₁ h₂ h₃ h₄ h₅ h₆

lemma upperOff {i j : I} (h : upperDot i j = 0) :
    i ≠ j ∧ ¬levi (canonical i - canonical j) := by
  rw [upperDot_val] at h
  constructor
  · rintro rfl
    rw [(canonical_weight i).1.1] at h
    contradiction
  · rw [levi_sub_iff, h]
    decide

lemma upperRoot {i j : I} (h : upperDot i j = 4) :
    levi (canonical i - canonical j) := by
  rwa [levi_sub_iff, ← upperDot_val]

variable {k : Type} [Field k] {Y : M k}

lemma upperWitness_zero (hy : UpperNormal Y) {i j t : I}
    (hw : upperWitness i j t) : Y i j = 0 := by
  obtain ⟨hv,hr,hz⟩ := hw
  let r := canonical j - canonical t
  have hl := upperRoot hr
  have hp : canonical j = canonical t + r := by
    dsimp only [r]
    abel
  have hn : ∀ l, canonical i ≠ canonical l + r := by
    intro l he
    have hd := (shifted_dot hl he).1
    rw [dot_comm, dot_sub, ← upperDot_val, ← upperDot_val] at hd
    omega
  have he := (hy r hl).van i t (upperOff hz).1 (upperOff hz).2
  rw [Matrix.add_apply, upperMulN _ _ _ hp, upperNMul_zero _ _ _ _ hn, add_zero] at he
  exact he

lemma upperDiag_step (hy : UpperNormal Y) (i j p q : I) (h : upperSquare i j p q)
    (hj : Y j j = 0) (hp : Y p p = 0) (hq : Y q q = 0) : Y i i = 0 := by
  let r := canonical i - canonical j
  have hl := upperRoot h.1
  have he := upperSquare_eq h
  have hi : canonical i = canonical j + r := by
    dsimp only [r]
    abel
  have ht : canonical p = canonical q + r := by
    dsimp only [r]
    rw [he]
    abel
  have hx := (hy r hl).equ i j p q hl he
  rw [Matrix.add_apply, Matrix.add_apply, upperMulN _ _ _ hi, upperNMul _ _ _ hi,
    upperMulN _ _ _ ht, upperNMul _ _ _ ht, hj, hp, hq, add_zero, add_zero] at hx
  exact hx

lemma upperSquare_compare [CharP k 2] (hy : UpperNormal Y) {i j p q : I}
    (h : upperSquare i j p q) : Y i j = Y p q := by
  let r := canonical j - canonical q
  have hl := upperRoot h.2.2.2.1
  have ho := upperOff h.2.2.2.2.1
  have hj : canonical j = canonical q + r := by
    dsimp only [r]
    abel
  have hi : canonical i = canonical p + r := by
    dsimp only [r]
    rw [← sub_add_cancel (canonical i) (canonical j), upperSquare_eq h]
    abel
  have hx := (hy r hl).van i q ho.1 ho.2
  rw [Matrix.add_apply, upperMulN _ _ _ hj, upperNMul _ _ _ hi] at hx
  exact CharTwo.add_eq_zero.mp hx

end CPMS
end
end

section
/- The span of the root shifts and their opposite-root brackets is invariant
   under conjugation by the generating transvections. -/
noncomputable section
namespace CPMS

def upperSpan (k : Type) [Field k] : Submodule k (M k) :=
  Submodule.span k {Y | ∃ r, levi r ∧ (Y = upperN k r ∨ Y = upperD k r)}

variable {k : Type} [Field k]

lemma upperN_mem {r : H} (hr : levi r) : upperN k r ∈ upperSpan k :=
  Submodule.subset_span ⟨r,hr,Or.inl rfl⟩

lemma upperD_mem {r : H} (hr : levi r) : upperD k r ∈ upperSpan k :=
  Submodule.subset_span ⟨r,hr,Or.inr rfl⟩

lemma upperSpan_good {Y : M k} (h : Y ∈ upperSpan k) : UpperGood Y := by
  induction h using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨r,hr,rfl|rfl⟩ := h
    · exact upperN_good hr
    · exact upperD_good _
  | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | add Y Z _ _ hY hZ =>
    constructor
    · intro i j hn hl
      rw [Matrix.add_apply, hY.van i j hn hl, hZ.van i j hn hl, zero_add]
    · intro i j p q hl he
      rw [Matrix.add_apply, Matrix.add_apply, hY.equ i j p q hl he, hZ.equ i j p q hl he]
  | smul c Y _ hY =>
    constructor
    · intro i j hn hl
      rw [Matrix.smul_apply, hY.van i j hn hl, smul_zero]
    · intro i j p q hl he
      rw [Matrix.smul_apply, Matrix.smul_apply, hY.equ i j p q hl he]

lemma upperExpand (r : H) (t : k) (Y : M k) :
    X k canonical r t * Y * adj (X k canonical r t) =
      Y + t • (upperN k r * Y + Y * upperN k r) +
        (t*t) • (upperN k r * Y * upperN k r) := by
  rw [adj_X, upper_X]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, mul_smul]
  abel

variable [CharP k 2]

lemma upperSpan_X {r : H} (hr : levi r) (t : k) {Y : M k} (h : Y ∈ upperSpan k) :
    X k canonical r t * Y * adj (X k canonical r t) ∈ upperSpan k := by
  induction h using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨s,hs,rfl|rfl⟩ := h
    · rw [upperExpand]
      refine Submodule.add_mem _ (Submodule.add_mem _ (upperN_mem hs)
        (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
      · by_cases he : r+s=0
        · rw [upperCommOpp hr hs he]
          exact upperD_mem hr
        · rw [upperComm hr hs he]
          split
          · exact upperN_mem (upper_levi_add hr hs (by assumption))
          · exact Submodule.zero_mem _
      · rw [upperNNN hr hs]
        split
        · exact upperN_mem hr
        · exact Submodule.zero_mem _
    · rw [upperExpand, upperDiagComm hs, upperDiagTriple hr, smul_zero, add_zero]
      exact Submodule.add_mem _ (upperD_mem hs)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (upperN_mem hr)))
  | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
  | add Y Z _ _ hY hZ =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hY hZ
  | smul c Y _ hY =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hY

lemma upperSpan_G {g : M k} (hg : g ∈ G k canonical) :
    ∀ Y ∈ upperSpan k, g * Y * adj g ∈ upperSpan k := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨r,hr,t,rfl⟩ := hx
    exact fun _ h => upperSpan_X hr t h
  | one =>
    intro Y hY
    rw [adj_one, one_mul, mul_one]
    exact hY
  | mul x y _ _ hx hy =>
    intro Y hY
    rw [adj_mul_rev, mul_assoc x y, ← mul_assoc (x * (y * Y)), mul_assoc x (y * Y)]
    exact hx _ (hy _ hY)

end CPMS
end
end

section
/- Recover the diagonal using the endpoint columns and six listed slots.
   Each fourth corner is deduced from the other three, and every rectangle
   is checked directly against its canonical weights. -/
noncomputable section
namespace CPMS

variable {k : Type} [Field k] {Y : M k}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
lemma upperDiagonal_zero (hy : UpperNormal Y) (h0 : Y 0 0 = 0) (h55 : Y 55 55 = 0)
    (h : ∀ n : Fin 78, Y (upperSlot n.val).1 (upperSlot n.val).2 = 0) :
    ∀ i, Y i i = 0 := by
  have h2 : Y 2 2 = 0 := h 72
  have h9 : Y 9 9 = 0 := h 73
  have h13 : Y 13 13 = 0 := h 74
  have h14 : Y 14 14 = 0 := h 75
  have h17 : Y 17 17 = 0 := h 76
  have h25 : Y 25 25 = 0 := h 77
  have h1 := upperDiag_step hy 1 2 9 14 (by decide +kernel) h2 h9 h14
  have h4 := upperDiag_step hy 4 2 17 13 (by decide +kernel) h2 h17 h13
  have h5 := upperDiag_step hy 5 14 17 25 (by decide +kernel) h14 h17 h25
  have h6 := upperDiag_step hy 6 1 14 5 (by decide +kernel) h1 h14 h5
  have h7 := upperDiag_step hy 7 1 14 4 (by decide +kernel) h1 h14 h4
  have h12 := upperDiag_step hy 12 1 25 9 (by decide +kernel) h1 h25 h9
  have h18 := upperDiag_step hy 18 1 25 4 (by decide +kernel) h1 h25 h4
  have h21 := upperDiag_step hy 21 2 17 1 (by decide +kernel) h2 h17 h1
  have h23 := upperDiag_step hy 23 2 18 1 (by decide +kernel) h2 h18 h1
  have h26 := upperDiag_step hy 26 5 18 1 (by decide +kernel) h5 h18 h1
  have h28 := upperDiag_step hy 28 1 14 0 (by decide +kernel) h1 h14 h0
  have h31 := upperDiag_step hy 31 1 21 0 (by decide +kernel) h1 h21 h0
  have h33 := upperDiag_step hy 33 1 23 0 (by decide +kernel) h1 h23 h0
  have h32 := upperDiag_step hy 32 1 55 33 (by decide +kernel) h1 h55 h33
  have h3 := upperDiag_step hy 3 0 32 17 (by decide +kernel) h0 h32 h17
  have h8 := upperDiag_step hy 8 0 28 3 (by decide +kernel) h0 h28 h3
  have h10 := upperDiag_step hy 10 0 31 8 (by decide +kernel) h0 h31 h8
  have h11 := upperDiag_step hy 11 0 33 8 (by decide +kernel) h0 h33 h8
  have h15 := upperDiag_step hy 15 0 32 5 (by decide +kernel) h0 h32 h5
  have h16 := upperDiag_step hy 16 0 32 4 (by decide +kernel) h0 h32 h4
  have h19 := upperDiag_step hy 19 2 15 1 (by decide +kernel) h2 h15 h1
  have h20 := upperDiag_step hy 20 2 16 1 (by decide +kernel) h2 h16 h1
  have h22 := upperDiag_step hy 22 0 32 1 (by decide +kernel) h0 h32 h1
  have h24 := upperDiag_step hy 24 3 18 1 (by decide +kernel) h3 h18 h1
  have h27 := upperDiag_step hy 27 10 18 1 (by decide +kernel) h10 h18 h1
  have h29 := upperDiag_step hy 29 1 19 0 (by decide +kernel) h1 h19 h0
  have h30 := upperDiag_step hy 30 1 20 0 (by decide +kernel) h1 h20 h0
  have h34 := upperDiag_step hy 34 1 24 0 (by decide +kernel) h1 h24 h0
  have h35 := upperDiag_step hy 35 1 25 0 (by decide +kernel) h1 h25 h0
  have h36 := upperDiag_step hy 36 1 26 0 (by decide +kernel) h1 h26 h0
  have h37 := upperDiag_step hy 37 2 22 0 (by decide +kernel) h2 h22 h0
  have h38 := upperDiag_step hy 38 2 24 0 (by decide +kernel) h2 h24 h0
  have h39 := upperDiag_step hy 39 2 25 0 (by decide +kernel) h2 h25 h0
  have h40 := upperDiag_step hy 40 2 26 0 (by decide +kernel) h2 h26 h0
  have h41 := upperDiag_step hy 41 1 27 0 (by decide +kernel) h1 h27 h0
  have h42 := upperDiag_step hy 42 3 25 0 (by decide +kernel) h3 h25 h0
  have h43 := upperDiag_step hy 43 3 26 0 (by decide +kernel) h3 h26 h0
  have h44 := upperDiag_step hy 44 4 26 0 (by decide +kernel) h4 h26 h0
  have h45 := upperDiag_step hy 45 6 26 0 (by decide +kernel) h6 h26 h0
  have h46 := upperDiag_step hy 46 2 27 0 (by decide +kernel) h2 h27 h0
  have h47 := upperDiag_step hy 47 3 27 0 (by decide +kernel) h3 h27 h0
  have h48 := upperDiag_step hy 48 4 27 0 (by decide +kernel) h4 h27 h0
  have h49 := upperDiag_step hy 49 5 27 0 (by decide +kernel) h5 h27 h0
  have h50 := upperDiag_step hy 50 6 27 0 (by decide +kernel) h6 h27 h0
  have h51 := upperDiag_step hy 51 7 27 0 (by decide +kernel) h7 h27 h0
  have h52 := upperDiag_step hy 52 8 27 0 (by decide +kernel) h8 h27 h0
  have h53 := upperDiag_step hy 53 9 27 0 (by decide +kernel) h9 h27 h0
  have h54 := upperDiag_step hy 54 14 27 0 (by decide +kernel) h14 h27 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55

def upperAux (i j : I) : I :=
  ⟨(upperMark i j).val % 56, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2000000 in
lemma upperEndpoints (i : I) :
    upperWitness i 0 (upperAux i 0) ∨ upperWitness i 55 (upperAux i 55) := by
  revert i
  decide +kernel

lemma upperEndpoints_zero (hy : UpperNormal Y) (hw : ∀ i, Y i 0 + Y i 55 = 0)
    (i : I) : Y i 0 = 0 ∧ Y i 55 = 0 := by
  have he := hw i
  rcases upperEndpoints i with h|h
  · have hz := upperWitness_zero hy h
    rw [hz, zero_add] at he
    exact ⟨hz, he⟩
  · have hz := upperWitness_zero hy h
    rw [hz, add_zero] at he
    exact ⟨he, hz⟩

end CPMS
end
end

section
/- Differentiate the linear equations on conjugates at the identity.
   Vanishing on all group elements gives precisely the ideal membership
   needed for this argument, without any assumption on the field size. -/
noncomputable section
namespace CPMS

variable {k : Type} [Field k]

set_option maxRecDepth 5000 in
lemma upperGood_D {Y : M k} (h : Y ∈ tang k (A k canonical)) {F : M (R k)}
    (hf : ∀ g ∈ G k canonical, UpperGood (EMat g F)) :
    UpperGood (DMat Y F) := by
  constructor
  · intro i j hn hl
    change D Y (F i j) = 0
    apply D_mem h
    apply J_le_A k canonical
    exact mem_J.mpr fun g hg => (hf g hg).van i j hn hl
  · intro i j p q hl he
    have hm : F i j - F p q ∈ J k canonical := by
      apply mem_J.mpr
      intro g hg
      rw [map_sub, sub_eq_zero]
      exact (hf g hg).equ i j p q hl he
    have hd := D_mem h (J_le_A k canonical hm)
    rw [D_sub, sub_eq_zero] at hd
    exact hd

set_option maxRecDepth 5000 in
theorem upperNormal_of_tang [CharP k 2] {Y : M k} (h : Y ∈ tang k (A k canonical)) :
    UpperNormal Y := by
  intro r hr
  have hf : ∀ g ∈ G k canonical, UpperGood (EMat g (P * matC (upperN k r) * adj P)) := by
    intro g hg
    simp only [EMat_mul, EMat_adj, EMat_P, EMat_matC]
    exact upperSpan_good (upperSpan_G hg _ (upperN_mem hr))
  have hd := upperGood_D h hf
  simp only [DMat_mul, DMat_adj, DMat_P, DMat_matC, EMat_mul, EMat_adj,
    EMat_P, EMat_matC, adj_one, adj_of_mem_tang h, one_mul, mul_one, add_zero] at hd
  exact hd

end CPMS
end
end

section
/- Restricting to the selected 78 entries embeds the stabilizer tangent
   linearly into the 78-dimensional coordinate space. -/
noncomputable section
namespace CPMS

def upperProjection (k : Type) [Field k] :
    ↥(tang k (A k canonical)) →ₗ[k] (Fin 78 → k) where
  toFun Y n := Y.val (upperSlot n.val).1 (upperSlot n.val).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : Type} [Field k] [CharP k 2]

lemma upperProjection_zero {Y : M k} (hn : UpperNormal Y)
    (ha : adj Y = Y) (hw : ∀ i, Y i 0 + Y i 55 = 0)
    (h : ∀ n : Fin 78, Y (upperSlot n.val).1 (upperSlot n.val).2 = 0) :
    Y = 0 := by
  have hc := upperEndpoints_zero hn hw
  have hd := upperDiagonal_zero hn (hc 0).1 (hc 55).2 h
  have hs : ∀ n : Fin 132, Y (upperSlot n.val).1 (upperSlot n.val).2 = 0 := by
    intro n
    rcases upperSlot_spec n with hl|he|he
    · exact h ⟨n.val, hl⟩
    · rw [he]
      exact (hc _).1
    · rw [he]
      exact (hc _).2
  have he : ∀ i j p q : I, upperCover i j p q → Y p q = 0 → Y i j = 0 := by
    intro i j p q hc' hz
    rcases hc' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hrect
    · exact hz
    · change adj Y p q = 0
      rw [ha]
      exact hz
    · exact (upperSquare_compare hn hrect).trans hz
  ext i j
  rw [Matrix.zero_apply]
  rcases upper_grid i j with hle|hwit|hcov
  · rw [hle]
    exact hd _
  · exact upperWitness_zero hn hwit
  · exact he i j _ _ hcov (hs _)

set_option maxRecDepth 5000 in
lemma upperProjection_injective : Function.Injective (upperProjection k) := by
  intro y z hyz
  apply sub_eq_zero.mp
  apply Subtype.ext
  let v := y - z
  have hv : upperProjection k v = 0 := by
    rw [show v = y - z from rfl, map_sub, hyz, sub_self]
  exact upperProjection_zero (upperNormal_of_tang v.property)
    (adj_of_mem_tang v.property) (Yw_of_mem_tang v.property)
    (fun n => congrFun hv n)

theorem tang_A_le : Module.finrank k ↥(tang k (A k canonical)) ≤ 78 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (upperProjection_injective (k := k))

end CPMS
end
end
