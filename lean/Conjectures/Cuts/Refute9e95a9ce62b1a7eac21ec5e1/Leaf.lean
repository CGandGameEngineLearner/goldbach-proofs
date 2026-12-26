import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Certified
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.ScalarCover
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.CertifiedPart01

/- StripeGood -/
section

/- First sieve: the permitted scalar assignments must meet every
   nonzero address and light every one of the seven spare positions. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe

open JG11

def veto (x : ℕ) : ℕ :=
  let a := x ||| (x >>> 1024)
  let b := a ||| (a >>> 2048)
  b ||| (b >>> 3072)

def valid (x M : ℕ) := M &&& ((veto x &&& one 1024) ^^^ one 1024)

def supports (x a : ℕ) : Bool :=
  ((a &&& perm 0) != 0) && ((a &&& perm 1) != 0) &&
  ((a &&& perm 2) != 0) && ((a &&& perm 3) != 0) &&
  ((a &&& perm 4) != 0) && ((a &&& perm 5) != 0) &&
  ((a &&& perm 6) != 0) && ((a &&& perm 7) != 0) &&
  ((a &&& perm 8) != 0) && ((a &&& perm 9) != 0) &&
  ((a &&& (x >>> 7168)) != 0) && ((a &&& (x >>> 8192)) != 0) &&
  ((a &&& (x >>> 9216)) != 0) && ((a &&& (x >>> 10240)) != 0) &&
  ((a &&& (x >>> 11264)) != 0) && ((a &&& (x >>> 12288)) != 0) &&
  ((a &&& (x >>> 13312)) != 0)
def goodLoss (l : List ℕ) (M : ℕ) :=
  let x := fields 0 l
  let a := valid x M
  (a != 0) && supports x a

variable {f : ℕ → ℕ} {L : Block} {H : Family} {l : List ℕ} {M : ℕ}

lemma field_digit {a s j k : ℕ} (ha : a < 1024) (hj : j < 14)
    (size : s + l.length ≤ 10) (sub : l.toFinset ⊆ rows) (nd : l.Nodup)
    (ha' : ∀ i, ∀ hi : i < l.length, a.testBit (s+i) = true ↔ charge f l[i] k ≠ 0) :
    dig (fields s l) (1024*j+a) = reading f l.toFinset j k := by
  induction l generalizing s with
  | nil => simp [fields,digit_zero,reading]
  | cons i l ih =>
    obtain ⟨hm,hl⟩ := List.nodup_cons.mp nd
    have p : i ∈ rows := sub (by simp)
    have size' : s+1+l.length ≤ 10 := by simp only [List.length_cons] at size; omega
    have tail : l.toFinset ⊆ rows := fun x h => sub (by simpa using Or.inr h : x ∈ (i :: l).toFinset)
    have t (x : ℕ) (hx : x < l.length) :
        a.testBit (s+1+x) = true ↔ charge f l[x] k ≠ 0 := by
      have e := ha' (x+1) (by simp [hx])
      rw [show s+1+x = s+(x+1) by omega]
      exact e
    have m : a.testBit s = true ↔ charge f i k ≠ 0 := ha' 0 (by simp)
    rw [fields,digit_xor,ih size' tail hl t,reading,reading,List.toFinset_cons,
      sum_insert (by simpa using hm),Pi.add_apply]
    congr 1
    rw [dig,scatter_bit p (by omega) hj ha]
    by_cases u : charge f i k = 0
    · split_ifs <;> simp_all
    have v := (by decide : ∀ a : K, a ≠ 0 → a = 1) _ u
    rw [m.mpr u]
    split <;> simp_all

lemma assignment_bound (f : ℕ → ℕ) (n : l.length = 10) (k : ℕ) :
    assignment f l k < 1024 := by
  have z := assignment_lt f l k
  rw [n] at z
  exact z

lemma loss_nodup (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) : l.Nodup := by
  have h : l.toFinset.card = l.length := by
    rw [e,n]
    exact (manySplit g (by rw [c.m];decide)).1
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ℕ))).mp h

lemma actual_digit (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) {j : ℕ} (hj : j < 14) (k : ℕ) :
    dig (fields 0 l) (1024*j + assignment f l k) = reading f L j k := by
  rw [← e]
  exact field_digit (assignment_bound f n k) hj (by omega) (e.symm ▸ g.lost)
    (loss_nodup g c e n) (fun i hi => by simpa using assignment_spec f l k i hi)

lemma no_veto {x a : ℕ} (h : ∀ j < 7, x.testBit (1024*j+a) = false) :
    (veto x).testBit a = false := by
  have e0 : x.testBit a = false := by simpa using h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  have e6 := h 6 (by decide)
  simp only [veto,Nat.testBit_or,Nat.testBit_shiftRight,← Nat.add_assoc]
  simp only [e0,e1,e2,e3,e4,e5,e6,Bool.false_or]

lemma valid_bit (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true) (k : ℕ) :
    (valid (fields 0 l) M).testBit (assignment f l k) = true := by
  have h (j : ℕ) (hj : j < 7) :
      (fields 0 l).testBit (1024*j+assignment f l k) = false := by
    have h' := actual_digit g c e n (show j < 14 by omega) k
    rw [zero_reading g c.su hj,dig] at h'
    split at h'
    · simp at h'
    next hn => exact Bool.eq_false_iff.mpr hn
  rw [valid,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,no_veto h,hm,one,
    Nat.testBit_two_pow_sub_one,decide_eq_true (assignment_bound f n k)]
  rfl

lemma bit_nz {v a : ℕ} (h : v.testBit a = true) : v ≠ 0 := by
  intro hv
  simp [hv] at h

lemma nz_coord {v : ℕ → K} (h : v ≠ 0) : ∃ k, v k ≠ 0 := by
  by_contra! nh
  exact h (funext nh)

lemma support_ok {x a : ℕ} (p : ∀ j < 10, (a &&& perm j) ≠ 0)
    (q : ∀ j < 7, (a &&& (x >>> (1024*(7+j)))) ≠ 0) : supports x a = true := by
  simp only [supports,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p 0 (by decide),p 1 (by decide)⟩,p 2 (by decide)⟩,p 3 (by decide)⟩,
    p 4 (by decide)⟩,p 5 (by decide)⟩,p 6 (by decide)⟩,p 7 (by decide)⟩,p 8 (by decide)⟩,
    p 9 (by decide)⟩,q 0 (by decide)⟩,q 1 (by decide)⟩,q 2 (by decide)⟩,q 3 (by decide)⟩,
    q 4 (by decide)⟩,q 5 (by decide)⟩,q 6 (by decide)⟩

theorem goodLoss_true (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true) :
    goodLoss l M = true := by
  have h := valid_bit g c e n hm
  simp only [goodLoss,Bool.and_eq_true,bne_iff_ne]
  refine ⟨bit_nz (h 0),support_ok ?_ ?_⟩
  · intro j hj
    have lj : j < l.length := by omega
    have mem : l[j] ∈ L := by rw [← e,List.mem_toFinset]; exact List.getElem_mem _
    obtain ⟨k,hk⟩ := nz_coord (c.br _ (mem_image_of_mem owner mem))
    apply bit_nz (a := assignment f l k)
    rw [Nat.testBit_and,h,perm_spec (assignment_bound f n k) hj,(assignment_spec f l k j lj).mpr hk]
    rfl
  · intro j hj
    obtain ⟨k,hk⟩ := nz_coord (lit_reading g c hj)
    rw [← actual_digit g c e n (show 7+j < 14 by omega),dig] at hk
    apply bit_nz (a := assignment f l k)
    rw [Nat.testBit_and,h,Nat.testBit_shiftRight]
    split at hk
    next h' => rw [h'];rfl
    exact (hk rfl).elim

end TapeRigidity.JD04.Stripe
end

end

/- StripeWeight -/
section

/- Count occupied positions in one machine-independent natural number.
   Combine adjacent groups of 1, 2 and 4 bits within each byte. The
   total of the resulting byte counts is recovered modulo 255. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe

def pairsum (m k n : ℕ) := (n &&& m) + ((n >>> k) &&& m)
def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b + 256 * rep b n
def packed (r n : ℕ) := pairsum (rep 15 r) 4
  (pairsum (rep 51 r) 2 (pairsum (rep 85 r) 1 n))

def weight (n : ℕ) := packed 22 n % 255

def byted (u v : ℕ) := 2^8 * v + u

lemma byted_bit {u : ℕ} (v j : ℕ) (hu : u < 256) :
    (byted u v).testBit j = if j < 8 then u.testBit j else v.testBit (j-8) :=
  Nat.testBit_two_pow_mul_add v (i := 8) hu j

lemma byted_mask {a b m t k : ℕ} (ha : a < 256) (hm : m < 256)
    (lim : m < 2^(8-k)) :
    ((byted a b >>> k) &&& byted m t) =
      byted ((a >>> k) &&& m) ((b >>> k) &&& t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_shiftRight,byted_bit b _ ha,byted_bit t _ hm,
    byted_bit _ _ (Nat.and_lt_two_pow _ (n := 8) hm)]
  simp only [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases h : i < 8
  · simp only [h, ite_true]
    by_cases e : k+i < 8
    · rw [ite_eq_left e]
    · have hi : m < 2^i := lim.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hi]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (show ¬k+i < 8 by omega),
      show k+i-8 = k+(i-8) by omega]

lemma byted_sum {a b m t k : ℕ} (ha : a < 256) (hm : m < 256)
    (lim : m < 2^(8-k)) :
    pairsum (byted m t) k (byted a b) =
      byted (pairsum m k a) (pairsum t k b) := by
  have e := byted_mask (b := b) (t := t) (k := 0) ha hm hm
  simp only [Nat.shiftRight_zero] at e
  rw [pairsum,e,byted_mask ha hm lim]
  unfold byted pairsum
  omega

def count (r n : ℕ) := ∑ i ∈ range (8*r), if n.testBit i then 1 else 0

set_option maxHeartbeats 3000000 in
lemma byte_check : ∀ a ∈ range 256,
    pairsum 85 1 a < 256 ∧ pairsum 51 2 (pairsum 85 1 a) < 256 ∧
    pairsum 15 4 (pairsum 51 2 (pairsum 85 1 a)) = count 1 a := by
  decide +kernel

lemma step_packed {a b : ℕ} (ha : a < 256) (r : ℕ) :
    packed (r+1) (byted a b) = byted (count 1 a) (packed r b) := by
  obtain ⟨h1,h2,h3⟩ := byte_check a (mem_range.mpr ha)
  have e (m : ℕ) : rep m (r+1) = byted m (rep m r) := by rw [rep,Nat.add_comm]; rfl
  rw [packed,e,e,e,byted_sum ha (by decide) (by decide),byted_sum h1 (by decide) (by decide),
    byted_sum h2 (by decide) (by decide),h3]
  rfl

lemma step_count {a b : ℕ} (ha : a < 256) (r : ℕ) :
    count (r+1) (byted a b) = count 1 a + count r b := by
  unfold count
  rw [show 8*(r+1) = 8*1+8*r by omega,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [byted_bit b _ ha, ite_eq_left (show i < 8 from mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    rw [byted_bit b _ ha,ite_eq_right (show ¬ 8 * 1+i < 8 by omega),show 8 * 1+i-8=i by omega]

lemma packed_count (n r : ℕ) : packed r n % 255 = count r n % 255 := by
  induction r generalizing n with
  | zero => simp [packed,pairsum,rep,count]
  | succ r ih =>
    have h : n = byted (n % 256) (n/256) := (Nat.div_add_mod n 256).symm
    have ha := Nat.mod_lt n (show 0 < 256 by decide)
    rw [h,step_packed ha,step_count ha,byted]
    have := ih (n/256)
    omega

lemma weight_mask {X : Block} {w : ℕ} (hx : X ⊆ pts)
    (hw : ∀ i, w.testBit i = true ↔ i ∈ X) : weight w = X.card := by
  have e : count 22 w = X.card := by
    have eq : (range (8*22)).filter (fun i => w.testBit i) = X := by
      ext i
      rw [mem_filter,hw,and_iff_right_of_imp]
      intro hi
      exact mem_range.mpr ((mem_range.mp (hx hi)).trans (by decide))
    rw [count,sum_boole,eq,Nat.cast_id]
  rw [weight,packed_count,e,Nat.mod_eq_of_lt]
  exact (card_le_card hx).trans_lt (by rw [pcard]; decide)

end TapeRigidity.JD04.Stripe
end

end

/- StripeExact -/
section

/- Enumerate only assignments surviving the first sieve. One detected
   bit identifies an assignment, giving two possible point sets that
   differ by the fixed kernel vector. Both stripes together must light
   all losses and all points outside the gap and tip positions. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe

open JG11

def visit (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v != 0
  | n+1, v =>
    if v == 0 then false
    else
      let r := v &&& (v-1)
      p (v ^^^ r) || visit p n r

def codeTable : ℕ := 0x2e008c85382009b6010098a7e0070851023e8a505209ee654000f812003a218b4876510ac41c945ec121a911d5932a0014000293c0c0a626f8c0c2004c0fc2550087bccbd50018040108f00283117922a00a0606400ae04b5e0390800402200b082168004180090241885000154410a7d3600a002046481010855002a00280c58c0a9210d0c2fe20038008230e04524229ed186174aaf0284d196951eac909000421410444100a10a0246a64060604008256fa6c84a0260cd72216082bd252894d02a38311541adb2c1442f0160427488a48557520046c9856452aa12579b8020022094043a20022007a01c008c8a380440010331af1001100d13e20800215c26a3209b446106882c36124a2c858020485b019490ab6300805848bc8957121a4c51f0425813107c01a044069183cc161b07840220019b3b30005c18822b20450429aed4e71a044e2204c19264944080110601209000810031a840040718402828081247ac4036002088d800098a3ba858818223ec11646588f082400aa130037018b4c47e9ba001e191f94088301f9b8102014890247e0400620ba026010080e8645819631432d802024c00740400200ca20ea04830420828a802c405c884b882098401000881a14038643a9a09c64018ab51860a5c0300af810008c569aacc1a0018409a2b096497aa023e080072800620029094e20e02a12046900091479280160401176000a104e82ae10c2140504a1a032f4222a001800014483064008a812803138890a402042b96bf280840104edc00058553d224c36055840882d2d30abeb10060980408080a3201494040b4484409011c01fdf5494bd04812ef022d1519d22e10c0703a100ea1b7dac22800e0040863810090ae6b00086d3a3c8a12425b580ed400b0110024e1810c659d89cc2e851d818b033d1204a1217401008c00c0a2054884a21804a3c28194014b901190b904803680200104b400d002210151400a00328dc4884b8040999831690a2280408613abd8b5516580332c00074110081018108013809cc129d1485a80200291303215e010261a0858620f280a21a0c0cc055c0963e8c68908400c31ab04453117100934aa446e042424b566d4048558000d97a21610a0c9438161281183055258f6689642d805041a488a00125d2b8c76950c45a38a24d81709002c094202620500080ac5c216c6022014c0160b50d4801700903e40a28211cc08310236170160e2406a2fc2c0070204893839600016b0288484009084710586b53d042c41214ab80a14404f882c0308e4705a3020d782e11006010802260c0a2004e84c50604c3c21181140e43a500050640397060c0010f8a330e82492128688b4dc00c886b82209fd010098afb0868810223ec854161bad7830423a13007d008a4406a9930416844715abaa01b707d92018808279408580032493461b4e204480c406e29afd909320c038800010111260ba07a70280c800c0550f78c85f08600c90014182b1144381508228391460205544048e4100091800b48c321a840049c1ac19a8108a1b7492374008207c04304283cc0e413068e02124586331c82000304012d20222311a42a100006174100704366a6e2685a02408bb8010d887495108611ab6021132596e6be280a01104368101584758090c2a0918808a250dc2a5e0304e09806880050321148006070ca50040d1c050088594a404800200400340400a61060754002aca50024058885f826099501000000b14098753a888b4654189b491042341204e3e10b08756589443c1958c528813d7ca4002144080292e001020e5251a2060420a0d110179e4f3190a900c023504050040b4012078050b000028808035880038220929020218871351184c2a33015416190648c600641100d000000c53090ac80e1c18408823008626c0216e01807e8005a42394812603062d4045d580d74d79802300422f5066d315ed287242a507f14a62486fe57a000380205f6a114000efa40990c102809151443de3550007006047e48804416d521847c1d0f44030825d71282002e01401b0245000b2000a2008ca02285d000e9c8100001001034c0a010009c0260003651814248003a2a588008826410a83820001781110245289080004404c37a000a813107c002b4c5780a10812875b41ab81019aa03a211010800ae0c5a201de94250a0a6bc25541145288b510b502c039a02201013688130c871b41084883544b2e803280609050216880192d50838288741030418a21b3000f6030082018b0c41c890441a105d9489830056b7ba202a800218c085842390136210062c4445c586de8e790038244118b000020553020a0aa60410ca408b556b2a40038800147030200a8e111a830089989860002fa415448c40204e6410a4484c521c0341c034031a025541ee3021c0980360046262a4c950603402f82c2958082806390b904413ba06272151628830e8117b1207ac355a0e0e85482409e30104d8af61110050283e8854621b6b2b2080b8120027000a5c55f0a980081859402ba701720283103a0102684085870180d5621246294084c0464d4d85043700812670400344c962010f2144104a4a5b2dc4e0000d020007c8114002caa130038080881435043a4489200c0110014208804329929c81e8105412202109c9621000c0902b0e045200e1ad0e00440032241d01799d460801004411de062d101ba68120da111e168e0837ba328000c00008c38100188b6b4600591a3e0b52425a6b0d1042dc0200ed010b4c45a12b4414841b8188a9012c32c22140098214e045260aded4a4170e0ba215d5969b574e909204821e40645005ce62d0452151b16aca806eab8020090200ca3a21210a44b5001693211830102597506568040060015c9810402a5800054880f85032028bab643315001c00ea20020015e85240bc602800595105d9c908412041115b0e01000b568600d1201c122400b3142e2410702440cc019610aba2430808503909114202a25ef4049003104e01aa4850518b8c0e0f5e8423810058088221e2180240204000000a000509004202008012085e30800482c1114040c1042aa8230286187028e88009e146803622601fe031698aff1810871023fcb510603cf509442ce9200bf010b08477133480c991891088901fa91732010a88068a000222156d2240f44258481041059cf318018288017e0228110bc6a1805234341c022423c4e6ac856090089d001480a08056a8112a94838750009d5f86488817007dc0814cc7bdaa48161417c43b0b29b69583236809421ac046262b5054a21c0ead82068086d15aa3801300513760427000ca6a0209a640a06032832a29c2600b000480b82064001494308401201004260585b65d2c2941114ebc18018456483c83a091e84a90f2d7b0e90105e08044d2000012166d062020ea5804105d06e4c44041b0000aa504283450948c003065010082a584a4680885e024028c021618a38012800002b3821702008c2ac000f803041ca18b002619a9cc36980481808a1d8d8141000009809fa040062efe80e61d48aea2140591b29595001c00801300200100344ab103064141288a0011ebaa485a820095d020290aac315886802358114121ae4124042e802045ac00a001240a840389c404180880cde3b80216c01003eb08584239201420c062c42455490d89e0d109c0082118466d214562251420617b12aa0c016ce084856820052db2028827895489002227815400518c27c642d815003c8d0b085708ab4c5a8c10c0888b09913f4b214001c02303c0820864108405c880e20511002d4a04801304913570d2c0048960400b35503042280b29ebe0c85400448f703c2988ee340007870bf0856021be758344268101453803b4412e820c0301e4340818a0cf80172212811000060c680000a858303484242c08014051d7510a506c12410407104a3e0e3018658f020a888228ca640380260831831650a63a9100380a39c85716593f284242e2110437c08a1c57edb3043e811d55a9812de53b5120108080510005012224d2c40702240440d480ab40ed108d24c13c60404355ea4a4b0d8746708200836e661a40400a2008e811489a1fa50300c289e89854450e44c42481c1204d0018a44b29000042888470511a004938d81023c08002d8086a62d7000621a468dc082148075d59690b6048115f000b315b922f10c2116d048984b3dc370685700200fc0110c028b241183c1a0c89057403bc2f20c270120434c00a5c57d40a0038841941a9a72d8ea02a314408021ce0c5a50bcac4201e4eaae2845456d51805041c00800410400240e00811000104400a405826c402400180009ad03128024a5160041388d8b024019ab03c44208030027210b0034684988000440c483a2117c8239213a0080f2a0450626d649001b4a8e8204c191928e3880a7044122a042d3147241230d8616f02a62431307b8c00300600e0800088ad1814d834329680044643117e96000413008fc08a48517c839812911e45898b207ab869002a00804c20c584298e1187044e8e62c5c59042d0f90029004339e00682155840824da206106a20435e4f1280040060484a3028803b840911422af09164440a34e940060170003888a4c41f983484e815705098308641e8021520942564240200a00d1c01a8e812295140687ddc110bc00911ef0e2c105bd6a410f16117122a20b7cab0ac00300448a300808025410708717204834040194d1bf6422c0110b900ab4c47b080880a175f0429a101aa9c592110110028e080a621d211610d42cdc0948094508d4590b80681108042431070a25000065e602ac04011a11e886a82401e20100002c619598552088ca4600035519f400c2100059410b0c43b4908810155990a8a920b01d11203c8802424000000800876212048024110506099d29908520402580001014926a6b01a54290e880c034ccca400b8a409b401141807a052285020aa09d312199a19c40a7c1300aac08b00945ca30c1295048513aa29553faa236601005300c6a42a2811600c068f42531080a4178710a60481133060e0044560e1090351310a920b07c92a685f82401f48306c82da81408103a0f880670439c7974c200100478c08a58570520c4349d1c450b8f2d9b8e83102e00004ba04501217a0142044e2782c150d0709c9514a6000112a04282447022010e2614506a625312000000000000000000000000000000000000000000023228600b8030407a00a4c61e8a18c22111b0488a31c77a82900220000dd80c5842fb815a21640ae6254c481f200000000000000000000000000000000000000000000800000000000000000000000000000000000000000002000000000000000000000000000000000000000000008000000000000000000000000000000000000000000
def value (i : ℕ) := (codeTable >>> (177*i)) % (2^177)
def liftWord (w j : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l =>
    (if (w &&& perm j) == 0 then 0 else value i) ^^^ liftWord w (j+1) l

def choose (l : List ℕ) (v : ℕ) (p : ℕ → ℕ → Bool) :=
  visit (fun w =>
    let z := liftWord w 0 l
    p w z || p w (z ^^^ rootWord)) 1024 v

def fixedFree : ℕ := 0x7ffb217e09826640c5a628ccd5e61f4eafe2d5d5860

def exactLoss (l : List ℕ) (M : ℕ) : Bool :=
  let x := fields 0 l
  let v := valid x M
  choose l v (fun a u => weight u == 86 &&
    choose l v (fun b w => weight w == 80 && weight (u &&& w) == 43 &&
      ((u ||| w) &&& fixedFree) == fixedFree && supports x (a ||| b)))
lemma raise_limit {n : ℕ} (h : n.testBit 0 = true) : (n-1)/2 = n/2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  simp at h
  omega

lemma uniq_raise {n i j : ℕ} (hi : n.testBit i = true) (pi : (n-1).testBit i = false)
    (hj : n.testBit j = true) (pj : (n-1).testBit j = false) : i = j := by
  induction i generalizing n j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.testBit_add_one,raise_limit hi] at pj
      rw [Nat.testBit_add_one] at hj
      exact Bool.noConfusion (pj.symm.trans hj)
  | succ i ih =>
    rw [Nat.testBit_add_one] at hi pi
    cases j with
    | zero =>
      rw [raise_limit hj] at pi
      exact Bool.noConfusion (pi.symm.trans hi)
    | succ j =>
      rw [Nat.testBit_add_one] at hj pj
      have ev : n.testBit 0 = false := by
        by_contra! h
        rw [raise_limit (Bool.eq_true_of_not_eq_false h)] at pi
        exact Bool.noConfusion (pi.symm.trans hi)
      have eq : (n-1)/2 = n/2-1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at ev
        simp at ev
        omega
      rw [eq] at pi pj
      exact congrArg Nat.succ (ih hi pi hj pj)

lemma lowbit {n i : ℕ} (hi : n.testBit i = true)
    (p : ¬(n &&& (n-1)).testBit i = true) : n ^^^ (n &&& (n-1)) = 2^i := by
  have pi : (n-1).testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro k
    exact p (by simp [hi,k])
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
  by_cases e : i = j
  · subst j
    simp [hi,pi]
  cases h : n.testBit j
  · simp [e]
  cases h' : (n-1).testBit j
  · exact (e (uniq_raise hi pi h h')).elim
  simp [e]

lemma visit_yes {p : ℕ → Bool} {v a : ℕ} (ha : v.testBit a = true)
    (n : ℕ) (hp : p (2^a) = true) : visit p n v = true := by
  induction n generalizing v with
  | zero => exact bne_iff_ne.mpr (bit_nz ha)
  | succ n ih =>
    simp only [visit,beq_iff_eq,ite_eq_right (bit_nz ha),Bool.or_eq_true]
    by_cases e : (v &&& (v-1)).testBit a = true
    · exact Or.inr (ih e)
    rw [lowbit ha e]
    exact Or.inl hp
variable {f : ℕ → ℕ} {L : Block} {H : Family} {l : List ℕ} {M : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma value_checked : ∀ i ∈ rows, value i = code i := by decide +kernel

lemma selector_power {a j : ℕ} (ha : a < 1024) (hj : j < 10) :
    ((2^a &&& perm j) == 0) = !a.testBit j := by
  rw [Nat.and_comm,mask_test,perm_spec ha hj]

lemma lift_eq (g : State f L H) (c : FourPlan.Core f L) {a s k : ℕ}
    (ha : a < 1024) (size : s + l.length ≤ 10) (sub : l.toFinset ⊆ L)
    (ha' : ∀ i, ∀ hi : i < l.length, a.testBit (s+i) = true ↔ charge f l[i] k ≠ 0) :
    liftWord (2^a) s l = mix (takeRow (colored f k)) l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have hl : i ∈ L := sub (by simp)
    have p := g.lost hl
    have size' : s+1+l.length ≤ 10 := by simp only [List.length_cons] at size; omega
    have tail : l.toFinset ⊆ L := fun x h => sub (by simpa using Or.inr h : x ∈ (i :: l).toFinset)
    have t (x : ℕ) (hx : x < l.length) :
        a.testBit (s+1+x) = true ↔ charge f l[x] k ≠ 0 := by
      have e := ha' (x+1) (by simp [hx])
      rw [show s+1+x = s+(x+1) by omega]
      exact e
    have m : a.testBit s = true ↔ charge f i k ≠ 0 := ha' 0 (by simp)
    rw [liftWord,ih size' tail t,selector_power ha (by omega),value_checked _ p]
    change _ = takeRow (colored f k) i ^^^ mix (takeRow (colored f k)) l
    have e : ((colored f k ∩ row i).card : K) = charge f i k :=
      (color_row f k p).trans (congrFun (row_charge g c.su hl) k)
    rw [takeRow,e]
    by_cases h : charge f i k = 0
    · have hs := Bool.eq_false_iff.mpr (mt m.mp (not_not.mpr h))
      rw [hs,ite_eq_left h]
      rfl
    rw [m.mpr h,ite_eq_right h]
    rfl

lemma lift_actual (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (k : ℕ) :
    liftWord (2 ^ assignment f l k) 0 l = pack (colored f k) ^^^ adjust (colored f k) := by
  rw [lift_eq g c (a := assignment f l k) (k := k) (assignment_bound f n k)
    (by omega) (by rw [e]) (fun i hi => by simpa using assignment_spec f l k i hi)]
  apply dig_ext
  intro j
  rw [mix_digit _ _ (loss_nodup g c e n),e,← reconstructed g c.su,Finset.sum_apply]
  exact sum_congr rfl (fun i hi => row_select g c.su hi j k)

lemma choose_actual (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true)
    (k : ℕ) {p : ℕ → ℕ → Bool} (yes : p (2 ^ assignment f l k) (pack (colored f k)) = true) :
    choose l (valid (fields 0 l) M) p = true := by
  unfold choose
  apply visit_yes (valid_bit g c e n hm k)
  simp only [lift_actual g c e n,Bool.or_eq_true]
  rw [adjust]
  split
  · exact Or.inr (by simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using yes)
  exact Or.inl (by simpa only [Nat.xor_zero] using yes)
lemma upper_dark (f : ℕ → ℕ) (x : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    label f x k = 0 := by
  have d : f x ∉ RGTwo.stripe k := by
    intro h
    obtain ⟨j,hj,_⟩ := mem_image.mp h
    have b : RGTwo.code j < 2^2 := by
      unfold RGTwo.code
      split_ifs <;> decide
    have t := Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by decide) hk))
    exact Bool.noConfusion (t.symm.trans (mem_filter.mp hj).2)
  simp [label,JEight.tint,d]

lemma both_dark {x : ℕ} (h : label f x ≠ 0) :
    label f x 0 ≠ 0 ∨ label f x 1 ≠ 0 := by
  by_contra! e
  apply h
  funext k
  rcases k with _|_|k
  · exact e.1
  · exact e.2
  exact upper_dark f x (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma free_info : fixedFree < 2^171 ∧ ∀ x ∈ pts, fixedFree.testBit x = true →
    x ∉ par.image gap ∧ x ∉ pairs.image tip := by decide +kernel

lemma free_cover (c : FourPlan.Core f L) :
    ((pack (colored f 0) ||| pack (colored f 1)) &&& fixedFree) = fixedFree := by
  classical
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_and,Nat.testBit_or]
  cases e : fixedFree.testBit x
  · simp
  have hx : x ∈ pts := mem_range.mpr (by
    by_contra! h
    have eq := Nat.testBit_lt_two_pow (free_info.1.trans_le (Nat.pow_le_pow_right (by decide) h))
    exact Bool.noConfusion (eq.symm.trans e))
  have nz : label f x ≠ 0 := by
    intro z
    obtain ⟨np,nt⟩ := free_info.2 _ hx e
    have hm : x ∈ fixed L := c.fixedEq ▸ (mem_filter.mpr ⟨hx,z⟩ : x ∈ blank (label f))
    rcases mem_union.mp hm with u | u
    · exact np (image_mono gap (show clean L ⊆ par from fun _ h => clean_sub h) u)
    exact nt (image_mono tip (show links L \ L ⊆ pairs from
      fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1) u)
  have pt (k : ℕ) (h : label f x k ≠ 0) : (pack (colored f k)).testBit x = true := by
    rw [pack_spec,colored,mem_filter]
    exact ⟨hx,by by_contra t; exact h (by simp [label,JEight.tint,t])⟩
  rw [Bool.and_true,Bool.or_eq_true]
  exact (both_dark nz).imp (pt 0) (pt 1)

lemma both_hit {u : ℕ} {j : ℕ} (p : j = 0 ∨ j = 1)
    (h : u.testBit (assignment f l j) = true) :
    ((2 ^ assignment f l 0 ||| 2 ^ assignment f l 1) &&& u) ≠ 0 := by
  apply bit_nz (a := assignment f l j)
  rw [Nat.testBit_and,h,Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
  rcases p with rfl|rfl
  · exact .inl (Nat.testBit_two_pow_self ..)
  · exact .inr (Nat.testBit_two_pow_self ..)

lemma pair_support (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) :
    supports (fields 0 l) (2 ^ assignment f l 0 ||| 2 ^ assignment f l 1) = true := by
  apply support_ok
  · intro j hj
    have lj : j < l.length := by omega
    have mem : l[j] ∈ L := by rw [← e,List.mem_toFinset]; exact List.getElem_mem _
    have h := both_dark (c.br _ (mem_image_of_mem owner mem))
    rcases h with h|h
    · apply both_hit (f := f) (l := l) (j := 0) (.inl rfl)
      rw [perm_spec (assignment_bound f n 0) hj]
      exact (assignment_spec f l 0 j lj).mpr h
    · apply both_hit (f := f) (l := l) (j := 1) (.inr rfl)
      rw [perm_spec (assignment_bound f n 1) hj]
      exact (assignment_spec f l 1 j lj).mpr h
  · intro j hj
    have t (k : ℕ) (nz : label f (spare j) k ≠ 0) :
        (fields 0 l >>> (1024*(7+j))).testBit (assignment f l k) = true := by
      have h := actual_digit g c e n (show 7+j < 14 by omega) k
      have r : reading f L (7+j) = label f (spare j) := by
        refine Eq.trans ?_ (spare_reconstruct g c.su j hj)
        apply sum_congr rfl
        intro i hi
        rw [(tag14_checked i (g.lost hi)).2.2 _ (mem_range.mpr hj)]
        rfl
      rw [r,dig] at h
      rw [Nat.testBit_shiftRight]
      split at h
      next z => exact z
      exact (nz h.symm).elim
    rcases both_dark (spare_lit c j hj) with h|h
    · exact both_hit (.inl rfl) (t _ h)
    · exact both_hit (.inr rfl) (t _ h)

theorem exactLoss_true (g : State f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true) :
    exactLoss l M = true := by
  unfold exactLoss
  apply choose_actual g c e n hm 0
  have w (k : ℕ) : weight (pack (colored f k)) = (RGTwo.stripe k).card :=
    (weight_mask (color_admissible g k).1 (pack_spec _)).trans (color_card g k)
  rw [w,stripe_sizes.1]
  simp only [beq_self_eq_true,Bool.true_and]
  apply choose_actual g c e n hm 1
  have wi : weight (pack (colored f 0) &&& pack (colored f 1)) = 43 := by
    refine (weight_mask (X := colored f 0 ∩ colored f 1)
      (inter_subset_left.trans (color_admissible g 0).1) ?_).trans (color_both g)
    intro i
    rw [Nat.testBit_and,Bool.and_eq_true,pack_spec,pack_spec,mem_inter]
  rw [w,stripe_sizes.2.1,wi,free_cover c,pair_support g c e n]
  simp


end TapeRigidity.JD04.Stripe
end

end

/- PostCover -/
section

/- Recheck a candidate side after the active local representatives
   have been specified. If the only part of a two-point row outside
   the anchor is an allowed gap, that row can be omitted from the cover. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan
open Wide Wide.Scalar

namespace Post

abbrev Case := Block × List Alt

variable {f : ℕ → ℕ} {L K B U X : Block} {H : Family}
  {i j x v p : ℕ} {s : Bool} {z : Case} {es : List Alt} {D : Script}

def lost (z : Case) : Block := z.1 ∪ z.2.toFinset.biUnion Alt.arms

structure Actual (L : Block) (H : Family) (z : Case) : Prop where
  parEq : par ∩ L = z.1
  ok : ∀ a ∈ z.2, Valid L H a
  table : L = lost z

def localUsed (es : List Alt) := ∃ a ∈ es, a.free = true ∨ a.hosts ≠ par

instance (es : List Alt) : Decidable (localUsed es) := by unfold localUsed; infer_instance

lemma Actual.cost (az : Actual L H z) (c : localUsed z.2) : LocalCost L H := by
  obtain ⟨a,h,q⟩ := c
  exact (az.ok _ h).localCost q

def owes (es : List Alt) (i : ℕ) := ∃ a ∈ es, a.carrier = true ∧ i = a.i

instance (es : List Alt) (i : ℕ) : Decidable (owes es i) := by unfold owes; infer_instance

lemma Actual.miss (az : Actual L H z) (h : owes z.2 i) : Miss L H i := by
  obtain ⟨a,m,c,rfl⟩ := h
  exact (az.ok _ m).failed c

def stops (es : List Alt) (v p : ℕ) :=
  ∃ a ∈ es, p ∈ a.weak ∧ ¬ (a.two = false ∧ a.weak = baseWeak a.i) ∧
    ∀ j ∈ a.arms, Matching.near j = p →
      v.testBit (pivot j) = true ∧ v.testBit (tip (Matching.other j)) = true

instance (es : List Alt) (v p : ℕ) : Decidable (stops es v p) := by unfold stops; infer_instance

lemma stopped (g : State f L H) (c : Core f L) (az : Actual L H z)
    (u : U ∈ H) (wide : IsWide U) (side : X = U ∨ X = pts \ U)
    (n : bits v ⊆ pts \ X) (xg : gap p ∈ X)
    (h : stops z.2 v p) :
    ∃ r ∈ carrierRows L, gap p ∈ row r ∧ row r ⊆ X := by
  obtain ⟨a,ha,hp,no,ck⟩ := h
  have vld := az.ok a ha
  have split := vld.split.resolve_right (fun r => no ⟨r.1,r.2.1⟩)
  obtain ⟨j,hj,ej,W,w,_,loc,wj,_,act⟩ := split p hp
  rw [ej] at act
  have b := vld.sub hj
  have pj := broken_pair b
  have eq : pivot (Matching.other j) = gap p := congrArg gap ej
  obtain ⟨pk,eo,_⟩ := Matching.otherData pj
  obtain ⟨pv,t⟩ := ck _ hj ej
  have hit := (Matching.split pj ej act loc).1
  have gone {y : ℕ} (k : v.testBit y = true) : y ∉ X := by
    intro hy
    have dom := (side_data g c.su u wide side).1
    exact (mem_sdiff.mp (n (bits_mem.mpr ⟨dom hy,k⟩))).2 hy
  rw [← eq] at hit xg ⊢
  exact blocked_gap g c.su u wide side pj pk (Matching.otherKept c.su b) eo.symm
    w loc wj hit xg (gone pv) (gone t)

def redundant (B : Block) (a r : ℕ) :=
  r ∈ pairs ∧ base r ∈ B ∧ a.testBit (tip r) = true

instance (B : Block) (a r : ℕ) : Decidable (redundant B a r) := by
  unfold redundant
  infer_instance

def visible (K B : Block) (a v : ℕ) :=
  (plain K v).filter fun j => ¬ redundant B a j

def limits (z : Case) (B : Block) (a v : ℕ) :=
  ∀ p ∈ z.1, p ∈ B ∨ v.testBit (gap p) = true ∨ a.testBit (gap p) = true ∨ stops z.2 v p

instance (z : Case) (B : Block) (a v : ℕ) : Decidable (limits z B a v) := by
  unfold limits
  infer_instance

lemma cover (g : State f L H) (c : Core f L) (az : Actual L H z)
    (mi : Miss L H i) (t : Tagged L H i s U)
    (n : bits v ⊆ pts \ face pts U (pivot i))
    (clear : canStay v corners = 0) (q : limits z B (anchor i s) v) :
    let Y := face pts U (pivot i)
    ∀ x ∈ Y, (∃ p ∈ B, x = gap p) ∨
      ∃ r ∈ visible z.1 B (anchor i s) v, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
  let Y := face pts U (pivot i)
  let A := visible z.1 B (anchor i s) v
  have side := face_eq U (pivot i)
  obtain ⟨dom,onX,_⟩ := side_data g c.su t.mem t.wide side
  have anchored {x : ℕ} (a : (anchor i s).testBit x = true) :
      ∃ r ∈ A, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
    obtain ⟨kb,kp⟩ := mi.keep c.su
    have pos := t.pos
    rw [anchorRow (broken_pair mi.1)] at pos
    have parA := anchorPar (broken_pair mi.1) s
    have ca : anchorIndex i s ∈ carrierRows L := mem_carrierRows.mpr (.inl ⟨parA,anchorKept kb kp s⟩)
    refine ⟨anchorIndex i s,mem_filter.mpr ⟨in_plain az.parEq n ca pos,?_⟩,ca,asRow.mpr a,pos⟩
    exact fun r => (mem_range.mp parA).not_ge (mem_Ico.mp r.1).1
  dsimp only
  intro x hx
  have take (z : ∃ r ∈ carrierRows L, x ∈ row r ∧ row r ⊆ Y) :
      (∃ p ∈ B, x = gap p) ∨ ∃ r ∈ A, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
    obtain ⟨r,hr,xr,m⟩ := z
    by_cases skip : redundant B (anchor i s) r
    · rw [pair_row skip.1,mem_insert,mem_singleton] at xr
      rcases xr with e|e
      · exact .inl ⟨base r,skip.2.1,e⟩
      · exact .inr (anchored (e.symm ▸ skip.2.2))
    · exact .inr ⟨r,mem_filter.mpr ⟨in_plain az.parEq n hr m,skip⟩,hr,xr,m⟩
  rcases onX x hx with ⟨p,hp,rfl⟩|⟨p,r,y,rx,ry⟩|⟨e,m,hit,w,_⟩
  · rcases q p (az.parEq ▸ hp) with b|b|b|b
    · exact .inl ⟨p,b,rfl⟩
    · exact ((mem_sdiff.mp (n (bits_mem.mpr ⟨dom hx,b⟩))).2 hx).elim
    · exact .inr (anchored b)
    · exact take (stopped g c az t.mem t.wide side n hx b)
  · exact take ⟨r,y.carrier,rx,ry⟩
  · have k := still_there m (seed := v)
      (disjoint_left.mpr fun _ y z => (mem_sdiff.mp (n z)).2 (w y)) hit
    rw [clear,(bits_empty 0).mpr (by decide)] at k
    exact (notMem_empty _ k).elim

end Post
end TapeRigidity.JD04.FourPlan
end

end

/- PostSound -/
section

/- A certificate can exhibit a controlled wide cut beside a local
   dependence, two distinct controlled cuts, or two wide cuts with
   a common nonzero gap reading beside a local dependence. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan
open Wide Wide.Scalar

variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {p q : ℕ}

lemma LocalCost.notControlled (g : State f L H) (a : LocalCost L H)
    (u : U ∈ H) (n : Fresh L U) (w : IsWide U) (k : Controlled L U) : False := by
  obtain ⟨W,Z,h,b,⟨r,hr,s⟩,out,sz,all,dep⟩ := a
  have uz : U ∉ Z := by
    intro e
    obtain ⟨r,hr,s⟩ := (all _ e).2.2
    exact w r hr s
  have eq := uniqueModulo g (sz.trans (by decide)) (fun X h => ⟨(all _ h).1,(all _ h).2.1⟩)
    u h n b uz out k.modulo (dep.modulo (Subset.refl _))
  exact w r hr (eq.symm ▸ s)

namespace Post

variable {z : Case} {D E : Script}

def seed (D : Script) := anchor D.arm D.dir
def neg (z : Case) (D : Script) := mask z.1 D.arm D.dir D.steps
def pool (z : Case) (D : Script) := visible z.1 D.free (seed D) (neg z D)
def carries (z : Case) (D : Script) :=
  owes z.2 D.arm ∧ D.free ⊆ z.1 ∧ canStay (neg z D) corners = 0 ∧
    limits z D.free (seed D) (neg z D)

instance (z : Case) (D : Script) : Decidable (carries z D) := by unfold carries; infer_instance

def quiet (z : Case) (D : Script) :=
  carries z D ∧ D.free.card ≤ 1 ∧
    ((D.omitRow = 0 ∧ sep (pool z D) ∧ (pool z D ∩ kids).card ≤ 14) ∨
     (D.omitRow ∈ pairs ∧ owner D.omitRow ∈ z.1 ∧
      (D.free = ∅ ∨ base D.omitRow ∈ clean (lost z)) ∧
      sep ((pool z D).erase D.omitRow) ∧ ((pool z D).erase D.omitRow ∩ kids).card ≤ 8))

instance (z : Case) (D : Script) : Decidable (quiet z D) := by unfold quiet; infer_instance

def onePair (z : Case) (D : Script) (p q : ℕ) :=
  carries z D ∧ D.free = {p,q} ∧ sep (pool z D)

instance (z : Case) (D : Script) (p q : ℕ) : Decidable (onePair z D p q) := by
  unfold onePair
  infer_instance

abbrev Tag (L : Block) (H : Family) (D : Script) (U : Block) := Tagged L H D.arm D.dir U

lemma pick (g : State f L H) (c : Core f L) (az : Actual L H z)
    (k : carries z D) : ∃ U, Tag L H D U := by
  obtain ⟨U,V,u,v,_⟩ := (az.miss k.1).tags g c.su
  unfold Tag
  cases D.dir
  · exact ⟨U,u⟩
  · exact ⟨V,v⟩

lemma pickedCover (g : State f L H) (c : Core f L) (az : Actual L H z)
    (k : carries z D) (t : Tag L H D U) :
    let Y := face pts U (pivot D.arm)
    ∀ x ∈ Y, (∃ p ∈ D.free, x = gap p) ∨
      ∃ r ∈ pool z D, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y :=
  cover g c az (az.miss k.1) t (mask_sub g c.su az.parEq t D.steps) k.2.2.1 k.2.2.2

lemma quietSound (g : State f L H) (c : Core f L) (az : Actual L H z)
    (k : quiet z D) (t : Tag L H D U) : Controlled L U := by
  obtain ⟨kc,few,e⟩ := k
  have cv := pickedCover g c az kc t
  have sub := kc.2.1.trans az.parEq.symm.subset
  have side := face_eq U (pivot D.arm)
  rcases e with ⟨_,sep,cnt⟩|⟨pi,ow,live,sep,cnt⟩
  · exact controlledWithin g c.su c.br t.mem side (sep_rows sep) sub cv few cnt
  have keep : D.omitRow ∉ L :=
    wideKid_kept c.su (mem_wideKids.mpr ⟨pair_kid pi,(mem_inter.mp
      (az.parEq.symm ▸ ow : owner D.omitRow ∈ par ∩ L)).2⟩)
  refine drop_pair g c.su c.br t.mem side pi keep (sep_rows sep) cnt sub few ?_ ?_
  · intro a
    rw [az.table]
    exact live.resolve_left a.ne_empty
  · intro x hx
    rcases cv x hx with y|⟨r,m,h,rx,w⟩
    · exact .inr (.inl y)
    by_cases eq : r = D.omitRow
    · exact .inl (eq ▸ rx)
    · exact .inr (.inr ⟨r,mem_erase.mpr ⟨eq,m⟩,h,rx,w⟩)

lemma pairSound (g : State f L H) (c : Core f L) (az : Actual L H z) (lc : LocalCost L H)
    (ne : p ≠ q) (k : onePair z D p q) (t : Tag L H D U) : GapPair L U p q := by
  obtain ⟨kc,eq,sep⟩ := k
  have cv := pickedCover g c az kc t
  have sub := kc.2.1.trans az.parEq.symm.subset
  have m : D.free.card ≤ 2 := by rw [eq]; exact (card_insert_le _ _).trans (by simp)
  have a := pairWithin g c.su c.br t.mem (face_eq U (pivot D.arm))
    (sep_rows sep) sub cv m ne (.inl eq)
  rcases a with y|y|⟨r,m,y⟩
  · exact (lc.notShort g t.mem t.fresh t.wide y).elim
  · exact (lc.notZero g c t.mem t.fresh t.wide y).elim
  · exact mem_singleton.mp m ▸ y

def hit (a b : ℕ) := (a &&& b) % 2^171 ≠ 0

instance (a b : ℕ) : Decidable (hit a b) := by unfold hit; infer_instance

def conflict (z : Case) (D E : Script) :=
  (hit (seed D) (neg z E) ∨ hit (seed E) (neg z D)) ∧
  (hit (seed D) (seed E) ∨ hit (neg z D) (neg z E))

instance (z : Case) (D E : Script) : Decidable (conflict z D E) := by
  unfold conflict
  infer_instance

lemma clash {a b : ℕ} {X : Block} (h : hit a b)
    (p : bits a ⊆ X) (n : bits b ⊆ pts \ X) : False := by
  apply h
  rw [← bits_empty,bits_and]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ x y => (mem_sdiff.mp (n y)).2 (p x))

lemma different (g : State f L H) (c : Core f L) (az : Actual L H z)
    (t : Tag L H D U) (u : Tag L H E V) (k : conflict z D E) : U ≠ V := by
  intro e
  subst V
  have p : bits (seed D) ⊆ face pts U (pivot D.arm) := t.pos
  have q : bits (seed E) ⊆ face pts U (pivot E.arm) := u.pos
  have n : bits (neg z D) ⊆ pts \ face pts U (pivot D.arm) := mask_sub g c.su az.parEq t D.steps
  have m : bits (neg z E) ⊆ pts \ face pts U (pivot E.arm) := mask_sub g c.su az.parEq u E.steps
  have op := opposite (mem_powerset.mp (g.dom t.mem))
  rcases face_eq U (pivot D.arm) with a|a <;>
    rcases face_eq U (pivot E.arm) with b|b <;> rw [a] at p n <;> rw [b] at q m
  · exact k.1.elim (fun h => clash h p m) (fun h => clash h q n)
  · rw [op] at m
    exact k.2.elim (fun h => clash h p q) (fun h => clash h n (by rw [op];exact m))
  · rw [op] at n
    exact k.2.elim (fun h => clash h p (by rw [op];exact q)) (fun h => clash h n m)
  · exact k.1.elim (fun h => clash h p m) (fun h => clash h q n)

inductive Ticket where
  | single (D : Script)
  | two (D E : Script)
  | shared (p q : ℕ) (D E : Script)

def accepted (z : Case) : Ticket → Bool
  | .single D => decide (localUsed z.2 ∧ quiet z D)
  | .two D E => decide (quiet z D ∧ quiet z E ∧ conflict z D E)
  | .shared p q D E => decide (localUsed z.2 ∧ p ≠ q ∧
      onePair z D p q ∧ onePair z E p q ∧ conflict z D E)

lemma refute (g : State f L H) (c : Core f L) (az : Actual L H z)
    (ticket : Ticket) (ck : accepted z ticket = true) : False := by
  cases ticket with
  | single D =>
    rw [accepted,decide_eq_true_eq] at ck
    obtain ⟨U,t⟩ := pick g c az ck.2.1
    exact (az.cost ck.1).notControlled g t.mem t.fresh t.wide (quietSound g c az ck.2 t)
  | two D E =>
    rw [accepted,decide_eq_true_eq] at ck
    obtain ⟨a,b,k⟩ := ck
    obtain ⟨U,t⟩ := pick g c az a.1
    obtain ⟨V,u⟩ := pick g c az b.1
    exact different g c az t u k (uniqueControlled g t.mem u.mem t.fresh u.fresh
      (quietSound g c az a t) (quietSound g c az b u))
  | shared p q D E =>
    rw [accepted,decide_eq_true_eq] at ck
    obtain ⟨lc,ne,a,b,k⟩ := ck
    have charge := az.cost lc
    obtain ⟨U,t⟩ := pick g c az a.1
    obtain ⟨V,u⟩ := pick g c az b.1
    exact different g c az t u k (charge.samePair g c t.mem t.fresh t.wide
      (pairSound g c az charge ne a t) u.mem u.fresh u.wide (pairSound g c az charge ne b u))

def verify : List Case → List Ticket → Bool
  | [], _ => true
  | _ :: _, [] => false
  | z :: zs, t :: ts => accepted z t && verify zs ts

lemma sound (g : State f L H) (c : Core f L) {zs : List Case} {ts : List Ticket}
    (ok : verify zs ts = true) (mem : z ∈ zs) (az : Actual L H z) : False := by
  induction zs generalizing ts with
  | nil => simp at mem
  | cons a tail ih =>
    cases ts with
    | nil => simp [verify] at ok
    | cons t ts =>
      rw [verify,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|h
      · exact refute g c az t ok.1
      · exact ih ok.2 h

end Post
end TapeRigidity.JD04.FourPlan
end

end

/- FinalCases -/
section

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan

def finalCases : List (Block × List Alt) := [
  ({0,4,5,7},[carried {0,4,5,7} 39,singleWeak 51,singleWeak 64,singleWeak 69,carried {0,4,5,7} 70,singleFree 57]),
  ({0,4,5,7},[carried {0,4,5,7} 39,singleWeak 64,singleWeak 69,singleWeak 71,twinFree 34 34]),
  ({1,5,7,9},[singleWeak 31,singleWeak 51,carried {1,5,7,9} 55,singleWeak 69,singleWeak 73,carried {1,5,7,9} 76]),
  ({2,7,8,9},[carried {2,7,8,9} 49,singleWeak 51,singleWeak 72,singleWeak 73,carried {2,7,8,9} 82,singleFree 76]),
  ({2,5,6,11},[singleWeak 28,carried {2,5,6,11} 40,singleWeak 66,carried {2,5,6,11} 74,singleWeak 75,singleFree 59]),
  ({6,7,10,11},[carried {6,7,10,11} 52,carried {6,7,10,11} 60,carried {6,7,10,11} 61,singleWeak 71,singleWeak 74,singleWeak 75]),
  ({6,9,10,11},[singleWeak 29,carried {6,9,10,11} 40,carried {6,9,10,11} 51,singleWeak 55,carried {6,9,10,11} 61,singleWeak 74]),
  ({6,9,10,11},[singleWeak 29,singleWeak 53,carried {6,9,10,11} 60,singleWeak 75,twinFree 31 74]),
  ({0,4,6,12},[singleWeak 29,carried {0,4,6,12} 31,carried {0,4,6,12} 75,carried {0,4,6,12} 82,twinFree 33 76]),
  ({1,3,9,12},[singleWeak 49,carried {1,3,9,12} 53,carried {1,3,9,12} 62,singleWeak 67,singleWeak 73,carried {1,3,9,12} 74]),
  ({2,4,10,12},[carried {2,4,10,12} 36,carried {2,4,10,12} 53,carried {2,4,10,12} 75,singleWeak 76,carried {2,4,10,12} 78,singleFree 72]),
  ({4,5,10,12},[singleWeak 34,carried {4,5,10,12} 39,singleWeak 49,singleWeak 54,carried {4,5,10,12} 71,singleFree 58]),
  ({2,8,10,12},[singleWeak 49,singleWeak 52,singleWeak 74,carried {2,8,10,12} 81,twinFree 32 32]),
  ({2,3,7,13},[singleWeak 32,carried {2,3,7,13} 37,singleWeak 50,carried {2,3,7,13} 54,singleWeak 71,carried {2,3,7,13} 74]),
  ({4,6,7,13},[carried {4,6,7,13} 31,carried {4,6,7,13} 38,singleWeak 68,singleWeak 70,singleWeak 71,singleFree 33]),
  ({3,6,11,13},[carried {3,6,11,13} 40,singleWeak 50,carried {3,6,11,13} 52,carried {3,6,11,13} 54,carried {3,6,11,13} 74,singleWeak 75]),
  ({0,1,12,13},[carried {0,1,12,13} 35,twinWeak 50,carried {0,1,12,13} 54,carried {0,1,12,13} 72,singleWeak 76]),
  ({2,9,13,14},[singleWeak 32,carried {2,9,13,14} 34,singleWeak 44,singleWeak 50,carried {2,9,13,14} 52,carried {2,9,13,14} 61]),
  ({3,5,7,15},[carried {3,5,7,15} 28,singleWeak 45,singleWeak 51,carried {3,5,7,15} 55,singleWeak 69,carried {3,5,7,15} 74]),
  ({3,6,11,15},[carried {3,6,11,15} 28,singleWeak 29,singleWeak 33,singleWeak 75,carried {3,6,11,15} 79,singleFree 54]),
  ({0,11,12,15},[singleWeak 45,carried {0,11,12,15} 53,singleWeak 55,singleWeak 76,carried {0,11,12,15} 79,singleFree 31]),
  ({3,4,13,15},[carried {3,4,13,15} 37,singleWeak 50,singleWeak 58,singleWeak 67,singleWeak 68,carried {3,4,13,15} 74]),
  ({7,10,13,15},[singleWeak 51,carried {7,10,13,15} 57,singleWeak 58,singleWeak 70,carried {7,10,13,15} 76,singleFree 61]),
  ({5,7,14,15},[singleWeak 44,carried {5,7,14,15} 47,singleWeak 51,singleWeak 69,carried {5,7,14,15} 76,singleFree 49]),
  ({11,12,14,15},[carried {11,12,14,15} 53,singleWeak 57,singleWeak 58,singleWeak 76,carried {11,12,14,15} 79,singleFree 65]),
  ({10,13,14,15},[carried {10,13,14,15} 28,singleWeak 57,singleWeak 74,carried {10,13,14,15} 79,carried {10,13,14,15} 83,singleFree 75]),
  ({0,4,6,16},[carried {0,4,6,16} 42,singleWeak 46,singleWeak 63,singleWeak 64,carried {0,4,6,16} 65,singleWeak 68]),
  ({3,5,12,16},[carried {3,5,12,16} 37,singleWeak 46,singleWeak 67,singleWeak 69,twinFree 49 49]),
  ({8,13,14,16},[carried {8,13,14,16} 34,singleWeak 52,carried {8,13,14,16} 58,singleWeak 59,carried {8,13,14,16} 81,singleFree 73]),
  ({4,9,15,17},[carried {4,9,15,17} 28,singleWeak 47,singleWeak 53,carried {4,9,15,17} 78,carried {4,9,15,17} 79,singleFree 29]),
  ({2,4,9,18},[carried {2,4,9,18} 47,twinWeak 53,carried {2,4,9,18} 63,singleWeak 66,singleFree 49]),
  ({2,9,11,18},[twinWeak 32,singleWeak 48,singleWeak 53,carried {2,9,11,18} 61,singleFree 43]),
  ({1,13,14,18},[carried {1,13,14,18} 35,carried {1,13,14,18} 36,singleWeak 61,singleWeak 65,carried {1,13,14,18} 82,singleFree 30]),
  ({1,13,14,18},[singleWeak 44,carried {1,13,14,18} 53,singleWeak 61,carried {1,13,14,18} 62,singleWeak 65,singleFree 48]),
  ({4,7,17,18},[singleWeak 34,carried {4,7,17,18} 39,singleWeak 48,singleWeak 51,carried {4,7,17,18} 82,singleFree 41]),
  ({1,6,8,19},[carried {1,6,8,19} 40,singleWeak 42,singleWeak 52,singleWeak 65,carried {1,6,8,19} 71,carried {1,6,8,19} 83]),
  ({1,6,8,19},[carried {1,6,8,19} 40,singleWeak 42,singleWeak 52,singleWeak 65,carried {1,6,8,19} 83,singleFree 71]),
  ({0,11,12,19},[singleWeak 30,singleWeak 42,carried {0,11,12,19} 53,singleWeak 55,carried {0,11,12,19} 61,singleWeak 76]),
  ({5,8,13,19},[singleWeak 28,carried {5,8,13,19} 30,singleWeak 50,singleWeak 52,carried {5,8,13,19} 81,singleFree 32]),
  ({1,6,14,19},[carried {1,6,14,19} 40,singleWeak 44,singleWeak 63,carried {1,6,14,19} 71,carried {1,6,14,19} 78,singleFree 58]),
  ({7,11,14,19},[carried {7,11,14,19} 32,singleWeak 55,singleWeak 57,carried {7,11,14,19} 61,singleWeak 71,carried {7,11,14,19} 77]),
  ({7,11,14,19},[carried {7,11,14,19} 32,singleWeak 55,singleWeak 57,carried {7,11,14,19} 61,singleWeak 71,singleFree 77]),
  ({7,11,14,19},[carried {7,11,14,19} 32,singleWeak 55,singleWeak 57,carried {7,11,14,19} 61,carried {7,11,14,19} 77,singleFree 71]),
  ({2,7,15,19},[carried {2,7,15,19} 36,singleWeak 42,singleWeak 45,twinWeak 51,singleFree 39]),
  ({4,9,17,19},[singleWeak 42,carried {4,9,17,19} 50,twinWeak 53,carried {4,9,17,19} 83,singleFree 35]),
  ({9,14,17,19},[singleWeak 53,singleWeak 57,singleWeak 60,carried {9,14,17,19} 63,carried {9,14,17,19} 78,singleFree 83]),
  ({7,10,18,19},[carried {7,10,18,19} 32,singleWeak 42,singleWeak 51,singleWeak 54,singleWeak 61,singleFree 64]),
  ({5,6,7,20},[singleWeak 29,carried {5,6,7,20} 31,singleWeak 51,singleWeak 69,carried {5,6,7,20} 77,carried {5,6,7,20} 82]),
  ({3,5,8,20},[carried {3,5,8,20} 37,carried {3,5,8,20} 46,cleanWeak {3,5,8,20} 58,singleWeak 72,carried {3,5,8,20} 77,singleFree 63]),
  ({4,13,14,20},[singleWeak 34,carried {4,13,14,20} 38,singleWeak 43,carried {4,13,14,20} 52,carried {4,13,14,20} 56,singleFree 83]),
  ({3,7,15,20},[singleWeak 33,singleWeak 51,carried {3,7,15,20} 57,singleWeak 58,carried {3,7,15,20} 83,singleFree 75]),
  ({1,4,18,20},[carried {1,4,18,20} 42,singleWeak 43,singleWeak 61,singleWeak 65,singleWeak 68,singleFree 66]),
  ({10,13,18,20},[carried {10,13,18,20} 31,singleWeak 54,carried {10,13,18,20} 60,singleWeak 70,carried {10,13,18,20} 79,singleFree 73]),
  ({1,6,19,20},[carried {1,6,19,20} 30,singleWeak 31,singleWeak 42,singleWeak 63,carried {1,6,19,20} 77,singleFree 45]),
  ({15,16,19,20},[carried {15,16,19,20} 29,carried {15,16,19,20} 33,singleWeak 62,carried {15,16,19,20} 77,carried {15,16,19,20} 79,carried {15,16,19,20} 83]),
  ({1,9,12,21},[singleWeak 31,carried {1,9,12,21} 36,singleWeak 53,singleWeak 76,singleWeak 78,singleFree 30]),
  ({7,11,12,21},[singleWeak 37,singleWeak 51,singleWeak 55,carried {7,11,12,21} 61,singleWeak 76,singleFree 70]),
  ({11,12,14,21},[singleWeak 57,singleWeak 75,singleWeak 76,singleWeak 78,carried {11,12,14,21} 79,singleFree 30]),
  ({0,2,10,22},[singleWeak 32,carried {0,2,10,22} 42,carried {0,2,10,22} 71,singleWeak 79,twinFree 31 74]),
  ({4,6,12,22},[singleWeak 29,singleWeak 38,singleWeak 49,carried {4,6,12,22} 67,carried {4,6,12,22} 75,singleFree 53]),
  ({8,12,18,22},[singleWeak 49,carried {8,12,18,22} 58,singleWeak 61,carried {8,12,18,22} 62,singleWeak 72,singleWeak 79]),
  ({8,17,20,22},[twinWeak 38,singleWeak 43,carried {8,17,20,22} 69,singleWeak 72,singleFree 55]),
  ({3,9,21,22},[singleWeak 33,singleWeak 38,carried {3,9,21,22} 42,singleWeak 53,carried {3,9,21,22} 55,carried {3,9,21,22} 57]),
  ({9,12,21,22},[carried {9,12,21,22} 42,carried {9,12,21,22} 53,carried {9,12,21,22} 59,carried {9,12,21,22} 62,carried {9,12,21,22} 64,singleWeak 73]),
  ({3,16,21,22},[singleWeak 37,carried {3,16,21,22} 64,carried {3,16,21,22} 69,singleWeak 79,twinFree 46 46]),
  ({9,17,21,22},[carried {9,17,21,22} 48,carried {9,17,21,22} 59,singleWeak 60,carried {9,17,21,22} 64,carried {9,17,21,22} 70,singleFree 35]),
  ({12,20,21,22},[carried {12,20,21,22} 33,twinWeak 43,carried {12,20,21,22} 64,carried {12,20,21,22} 72,singleFree 57]),
  ({9,10,11,23},[singleWeak 55,carried {9,10,11,23} 61,singleWeak 73,singleWeak 74,singleWeak 80,singleFree 34]),
  ({6,11,12,23},[singleWeak 29,carried {6,11,12,23} 43,carried {6,11,12,23} 61,carried {6,11,12,23} 66,singleWeak 75,singleWeak 80]),
  ({5,12,14,23},[carried {5,12,14,23} 34,singleWeak 39,carried {5,12,14,23} 43,singleWeak 44,singleWeak 49,carried {5,12,14,23} 66]),
  ({7,13,14,23},[carried {7,13,14,23} 34,singleWeak 39,singleWeak 44,carried {7,13,14,23} 56,carried {7,13,14,23} 66,singleWeak 71]),
  ({4,9,17,23},[carried {4,9,17,23} 38,carried {4,9,17,23} 43,singleWeak 47,carried {4,9,17,23} 50,twinWeak 53]),
  ({9,10,17,23},[carried {9,10,17,23} 34,singleWeak 39,singleWeak 53,singleWeak 60,singleWeak 74,singleFree 29]),
  ({4,9,18,23},[singleWeak 34,carried {4,9,18,23} 43,carried {4,9,18,23} 50,singleWeak 53,singleWeak 61,carried {4,9,18,23} 82]),
  ({4,12,21,23},[carried {4,12,21,23} 43,carried {4,12,21,23} 53,carried {4,12,21,23} 64,carried {4,12,21,23} 66,carried {4,12,21,23} 75,singleWeak 76]),
  ({6,7,22,23},[singleWeak 38,carried {6,7,22,23} 65,carried {6,7,22,23} 70,singleWeak 71,singleWeak 80,singleFree 83]),
  ({2,3,7,24},[singleWeak 32,singleWeak 67,singleWeak 71,carried {2,3,7,24} 78,singleWeak 81,singleFree 70]),
  ({0,2,8,24},[singleWeak 40,carried {0,2,8,24} 41,carried {0,2,8,24} 55,singleWeak 66,carried {0,2,8,24} 67,carried {0,2,8,24} 73]),
  ({0,2,8,24},[singleWeak 40,carried {0,2,8,24} 41,singleWeak 66,carried {0,2,8,24} 67,carried {0,2,8,24} 73,singleFree 55]),
  ({3,7,8,24},[singleWeak 33,carried {3,7,8,24} 49,carried {3,7,8,24} 57,carried {3,7,8,24} 78,singleWeak 81,singleFree 70]),
  ({1,2,12,24},[singleWeak 31,carried {1,2,12,24} 73,singleWeak 76,singleWeak 81,twinFree 51 66]),
  ({0,2,14,24},[carried {0,2,14,24} 34,carried {0,2,14,24} 41,singleWeak 44,singleWeak 66,carried {0,2,14,24} 67,carried {0,2,14,24} 71]),
  ({0,2,14,24},[carried {0,2,14,24} 34,carried {0,2,14,24} 41,carried {0,2,14,24} 44,singleWeak 66,carried {0,2,14,24} 67,carried {0,2,14,24} 71]),
  ({10,13,16,24},[singleWeak 40,singleWeak 50,singleWeak 54,carried {10,13,16,24} 56,carried {10,13,16,24} 79,singleFree 30]),
  ({6,15,16,24},[carried {6,15,16,24} 28,singleWeak 29,singleWeak 40,singleWeak 45,singleWeak 46,carried {6,15,16,24} 79]),
  ({5,7,18,24},[twinWeak 28,carried {5,7,18,24} 39,carried {5,7,18,24} 75,singleWeak 81,carried {5,7,18,24} 82]),
  ({5,7,18,24},[twinWeak 28,carried {5,7,18,24} 39,singleWeak 81,carried {5,7,18,24} 82,singleFree 75]),
  ({5,15,18,24},[carried {5,15,18,24} 39,singleWeak 40,singleWeak 45,singleWeak 69,carried {5,15,18,24} 82,singleFree 49]),
  ({1,6,19,24},[singleWeak 40,carried {1,6,19,24} 41,carried {1,6,19,24} 44,singleWeak 63,carried {1,6,19,24} 71,singleFree 58]),
  ({2,9,20,24},[carried {2,9,20,24} 34,singleWeak 56,singleWeak 66,singleWeak 73,carried {2,9,20,24} 77,singleFree 42]),
  ({8,12,20,24},[singleWeak 49,carried {8,12,20,24} 51,singleWeak 56,singleWeak 72,singleWeak 81,singleFree 38]),
  ({12,14,20,24},[carried {12,14,20,24} 34,singleWeak 44,singleWeak 49,carried {12,14,20,24} 78,singleWeak 81,carried {12,14,20,24} 82]),
  ({12,14,20,24},[carried {12,14,20,24} 34,singleWeak 44,singleWeak 49,carried {12,14,20,24} 78,singleWeak 81,singleFree 82]),
  ({12,15,20,24},[twinWeak 45,singleWeak 49,carried {12,15,20,24} 51,singleWeak 56,singleFree 82]),
  ({14,18,20,24},[singleWeak 43,singleWeak 44,singleWeak 61,carried {14,18,20,24} 77,carried {14,18,20,24} 78,singleWeak 81]),
  ({0,17,21,24},[singleWeak 30,singleWeak 37,singleWeak 40,carried {0,17,21,24} 42,singleWeak 47,singleFree 51]),
  ({11,19,21,24},[singleWeak 55,carried {11,19,21,24} 61,singleWeak 62,singleWeak 78,singleWeak 81,singleFree 46]),
  ({18,20,21,24},[carried {18,20,21,24} 31,singleWeak 37,singleWeak 40,singleWeak 56,carried {18,20,21,24} 67,carried {18,20,21,24} 82]),
  ({20,21,22,24},[carried {20,21,22,24} 33,singleWeak 37,carried {20,21,22,24} 42,twinWeak 43,carried {20,21,22,24} 44]),
  ({8,12,23,24},[singleWeak 39,carried {8,12,23,24} 45,carried {8,12,23,24} 66,singleWeak 72,singleWeak 76,singleFree 54]),
  ({0,18,23,24},[carried {0,18,23,24} 31,carried {0,18,23,24} 41,singleWeak 64,carried {0,18,23,24} 66,carried {0,18,23,24} 71,singleWeak 81]),
  ({7,18,23,24},[twinWeak 39,singleWeak 40,carried {7,18,23,24} 65,carried {7,18,23,24} 82,singleFree 78]),
  ({8,22,23,24},[singleWeak 38,singleWeak 72,carried {8,22,23,24} 76,singleWeak 81,twinFree 39 39]),
  ({12,22,23,24},[carried {12,22,23,24} 30,singleWeak 39,carried {12,22,23,24} 44,carried {12,22,23,24} 62,singleWeak 76,singleFree 45]),
  ({6,7,8,25},[twinWeak 29,singleWeak 51,carried {6,7,8,25} 58,carried {6,7,8,25} 68,singleWeak 82]),
  ({1,3,9,25},[carried {1,3,9,25} 35,singleWeak 41,singleWeak 67,carried {1,3,9,25} 68,carried {1,3,9,25} 70,singleWeak 73]),
  ({1,3,9,25},[carried {1,3,9,25} 35,singleWeak 41,singleWeak 67,carried {1,3,9,25} 68,singleWeak 73,singleFree 70]),
  ({1,3,9,25},[singleWeak 41,singleWeak 67,carried {1,3,9,25} 68,carried {1,3,9,25} 70,singleWeak 73,singleFree 35]),
  ({3,13,14,25},[carried {3,13,14,25} 34,singleWeak 44,carried {3,13,14,25} 45,carried {3,13,14,25} 56,singleWeak 67,carried {3,13,14,25} 68]),
  ({1,9,17,25},[carried {1,9,17,25} 50,carried {1,9,17,25} 68,carried {1,9,17,25} 71,carried {1,9,17,25} 72,twinFree 41 41]),
  ({9,18,19,25},[singleWeak 42,singleWeak 48,carried {9,18,19,25} 50,carried {9,18,19,25} 61,singleWeak 82,singleFree 67]),
  ({4,13,21,25},[twinWeak 34,carried {4,13,21,25} 48,carried {4,13,21,25} 56,carried {4,13,21,25} 64,singleWeak 82]),
  ({2,18,22,25},[singleWeak 32,carried {2,18,22,25} 36,singleWeak 41,carried {2,18,22,25} 65,singleWeak 79,singleFree 55]),
  ({11,12,23,25},[carried {11,12,23,25} 43,carried {11,12,23,25} 56,singleWeak 75,singleWeak 76,singleWeak 80,singleFree 42]),
  ({3,13,24,25},[singleWeak 33,singleWeak 40,singleWeak 50,singleWeak 82,carried {3,13,24,25} 83,singleFree 70]),
  ({13,16,24,25},[carried {13,16,24,25} 28,singleWeak 59,singleWeak 70,carried {13,16,24,25} 79,singleWeak 82,singleFree 73]),
  ({12,20,24,25},[singleWeak 49,singleWeak 56,carried {12,20,24,25} 67,carried {12,20,24,25} 72,singleWeak 82,singleFree 59]),
  ({1,22,24,25},[carried {1,22,24,25} 35,singleWeak 38,singleWeak 40,singleWeak 41,carried {1,22,24,25} 44,carried {1,22,24,25} 45]),
  ({2,3,8,26},[singleWeak 35,carried {2,3,8,26} 37,twinWeak 52,carried {2,3,8,26} 75,singleFree 40]),
  ({2,10,15,26},[singleWeak 35,singleWeak 45,carried {2,10,15,26} 51,carried {2,10,15,26} 80,twinFree 31 74]),
  ({1,8,16,26},[carried {1,8,16,26} 30,singleWeak 35,singleWeak 46,singleWeak 65,carried {1,8,16,26} 69,singleFree 32]),
  ({3,5,17,26},[singleWeak 28,carried {3,5,17,26} 30,singleWeak 35,carried {3,5,17,26} 37,carried {3,5,17,26} 46,carried {3,5,17,26} 69]),
  ({3,10,21,26},[singleWeak 33,carried {3,10,21,26} 34,singleWeak 37,carried {3,10,21,26} 48,singleWeak 83,singleFree 72]),
  ({14,19,21,26},[singleWeak 44,carried {14,19,21,26} 46,carried {14,19,21,26} 48,singleWeak 62,singleWeak 78,singleWeak 83]),
  ({14,19,21,26},[singleWeak 44,carried {14,19,21,26} 46,carried {14,19,21,26} 48,singleWeak 62,carried {14,19,21,26} 78,singleWeak 83]),
  ({10,20,22,26},[singleWeak 56,singleWeak 74,singleWeak 79,carried {10,20,22,26} 81,singleWeak 83,singleFree 75]),
  ({15,17,23,26},[singleWeak 35,singleWeak 47,carried {15,17,23,26} 66,singleWeak 80,carried {15,17,23,26} 81,singleFree 74]),
  ({15,17,23,26},[singleWeak 35,singleWeak 47,carried {15,17,23,26} 66,carried {15,17,23,26} 80,carried {15,17,23,26} 81,singleFree 74]),
  ({2,12,24,26},[singleWeak 32,carried {2,12,24,26} 44,singleWeak 76,singleWeak 81,singleWeak 83,singleFree 50]),
  ({4,19,24,26},[singleWeak 35,carried {4,19,24,26} 44,carried {4,19,24,26} 67,singleWeak 81,twinFree 42 42]),
  ({5,23,24,26},[singleWeak 28,singleWeak 35,singleWeak 39,carried {5,23,24,26} 44,singleWeak 81,singleFree 50]),
  ({7,13,25,26},[carried {7,13,25,26} 45,carried {7,13,25,26} 57,carried {7,13,25,26} 61,singleWeak 71,twinFree 47 83]),
  ({13,14,25,26},[twinWeak 35,carried {13,14,25,26} 45,carried {13,14,25,26} 46,carried {13,14,25,26} 52,singleFree 47]),
  ({17,21,25,26},[singleWeak 41,carried {17,21,25,26} 46,twinWeak 47,carried {17,21,25,26} 80,singleFree 72]),
  ({21,22,25,26},[singleWeak 35,singleWeak 37,singleWeak 38,singleWeak 41,carried {21,22,25,26} 64,carried {21,22,25,26} 68]),
  ({0,8,9,27},[singleWeak 30,carried {0,8,9,27} 47,carried {0,8,9,27} 50,singleWeak 52,carried {0,8,9,27} 63,singleFree 32]),
  ({0,8,9,27},[carried {0,8,9,27} 30,carried {0,8,9,27} 47,carried {0,8,9,27} 50,singleWeak 52,carried {0,8,9,27} 63,singleFree 32]),
  ({0,8,9,27},[twinWeak 30,carried {0,8,9,27} 51,singleWeak 72,singleWeak 77,singleFree 46]),
  ({7,8,11,27},[carried {7,8,11,27} 57,singleWeak 72,singleWeak 75,carried {7,8,11,27} 76,singleWeak 77,singleFree 61]),
  ({2,4,15,27},[carried {2,4,15,27} 33,singleWeak 45,carried {2,4,15,27} 47,singleWeak 66,singleWeak 77,singleFree 28]),
  ({7,11,15,27},[carried {7,11,15,27} 28,singleWeak 51,carried {7,11,15,27} 57,singleWeak 75,carried {7,11,15,27} 82,singleFree 74]),
  ({1,2,17,27},[carried {1,2,17,27} 35,singleWeak 47,singleWeak 65,singleWeak 66,carried {1,2,17,27} 72,singleFree 40]),
  ({0,5,18,27},[carried {0,5,18,27} 29,carried {0,5,18,27} 47,twinWeak 48,carried {0,5,18,27} 63,singleFree 44]),
  ({0,8,19,27},[singleWeak 30,carried {0,8,19,27} 61,carried {0,8,19,27} 63,singleWeak 72,singleWeak 77,singleFree 67]),
  ({10,11,19,27},[carried {10,11,19,27} 32,singleWeak 42,carried {10,11,19,27} 51,singleWeak 54,carried {10,11,19,27} 61,singleWeak 77]),
  ({11,18,19,27},[carried {11,18,19,27} 31,carried {11,18,19,27} 32,singleWeak 36,singleWeak 42,singleWeak 48,carried {11,18,19,27} 63]),
  ({2,5,21,27},[singleWeak 32,singleWeak 36,carried {2,5,21,27} 48,carried {2,5,21,27} 72,singleWeak 78,singleFree 59]),
  ({2,8,21,27},[singleWeak 37,carried {2,8,21,27} 41,carried {2,8,21,27} 48,carried {2,8,21,27} 63,singleWeak 66,singleWeak 72]),
  ({2,8,21,27},[singleWeak 37,carried {2,8,21,27} 48,carried {2,8,21,27} 63,singleWeak 66,singleWeak 72,singleFree 41]),
  ({2,8,21,27},[carried {2,8,21,27} 47,carried {2,8,21,27} 48,singleWeak 52,carried {2,8,21,27} 54,carried {2,8,21,27} 73,singleWeak 78]),
  ({2,8,21,27},[carried {2,8,21,27} 47,carried {2,8,21,27} 48,singleWeak 52,carried {2,8,21,27} 54,carried {2,8,21,27} 73,singleFree 78]),
  ({2,8,21,27},[carried {2,8,21,27} 47,carried {2,8,21,27} 48,singleWeak 52,carried {2,8,21,27} 73,singleWeak 78,singleFree 54]),
  ({5,8,21,27},[carried {5,8,21,27} 39,carried {5,8,21,27} 48,singleWeak 52,carried {5,8,21,27} 63,singleWeak 78,singleFree 57]),
  ({9,12,21,27},[singleWeak 36,singleWeak 53,carried {9,12,21,27} 63,carried {9,12,21,27} 70,singleWeak 76,singleWeak 78]),
  ({9,12,21,27},[singleWeak 36,singleWeak 53,carried {9,12,21,27} 63,singleWeak 76,singleWeak 78,singleFree 70]),
  ({9,12,21,27},[carried {9,12,21,27} 41,carried {9,12,21,27} 63,singleWeak 73,singleWeak 76,twinFree 36 36]),
  ({8,18,23,27},[twinWeak 39,carried {8,18,23,27} 43,carried {8,18,23,27} 58,singleWeak 72,singleWeak 77]),
  ({8,18,23,27},[twinWeak 39,carried {8,18,23,27} 58,singleWeak 72,singleWeak 77,singleFree 43]),
  ({17,21,23,27},[carried {17,21,23,27} 30,singleWeak 36,singleWeak 37,singleWeak 47,carried {17,21,23,27} 48,carried {17,21,23,27} 66]),
  ({9,19,24,27},[singleWeak 36,twinWeak 40,singleWeak 73,carried {9,19,24,27} 82,singleFree 74]),
  ({6,8,25,27},[twinWeak 29,singleWeak 41,carried {6,8,25,27} 58,singleWeak 77,singleFree 52]),
  ({6,8,25,27},[singleWeak 41,singleWeak 52,carried {6,8,25,27} 58,singleWeak 77,twinFree 29 29]),
  ({10,13,25,27},[singleWeak 36,carried {10,13,25,27} 45,carried {10,13,25,27} 52,cleanWeak {10,13,25,27} 63,singleWeak 70,singleFree 39]),
  ({0,9,26,27},[singleWeak 30,singleWeak 35,carried {0,9,26,27} 41,singleWeak 53,singleWeak 77,singleFree 70]),
  ({3,10,26,27},[singleWeak 33,carried {3,10,26,27} 37,carried {3,10,26,27} 47,carried {3,10,26,27} 51,carried {3,10,26,27} 60,singleWeak 77]),
  ({7,15,26,27},[carried {7,15,26,27} 36,singleWeak 51,carried {7,15,26,27} 57,carried {7,15,26,27} 69,singleWeak 77,singleFree 38]),
  ({21,22,26,27},[singleWeak 37,carried {21,22,26,27} 42,carried {21,22,26,27} 47,carried {21,22,26,27} 76,singleWeak 79,singleFree 61]),
  ({1,25,26,27},[singleWeak 36,singleWeak 41,carried {1,25,26,27} 60,singleWeak 65,carried {1,25,26,27} 72,singleFree 46])]

end TapeRigidity.JD04.FourPlan
end

end

/- PostCases -/
section

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan

namespace Post

def tickets : List Ticket := [
  .single ⟨39,false,0,∅,[[10,17,27],[6]]⟩,
  .single ⟨39,false,0,∅,[[10,17,20,27],[]]⟩,
  .two ⟨55,false,0,{5},[[8,15,19],[]]⟩ ⟨55,true,0,∅,[[13,20,24],[2]]⟩,
  .single ⟨49,true,0,∅,[[4,147,14],[17]]⟩,
  .single ⟨74,true,33,∅,[[1,4,8,15,25],[]]⟩,
  .two ⟨52,false,0,{6},[[12,16],[27]]⟩ ⟨52,true,0,{6},[[17,21],[]]⟩,
  .two ⟨40,false,38,{11},[[7,25],[8]]⟩ ⟨40,true,0,{9},[[5,23,26],[]]⟩,
  .single ⟨60,false,0,{9},[[16,26],[]]⟩,
  .single ⟨75,true,0,{4},[[2,5,16,26],[15]]⟩,
  .two ⟨53,true,0,{1},[[8,18],[]]⟩ ⟨62,false,0,{1},[[18],[8]]⟩,
  .shared 2 4 ⟨36,false,0,{2,4},[[3,24],[18]]⟩ ⟨36,true,0,{2,4},[[19],[11,18]]⟩,
  .single ⟨71,true,0,{5},[[22,26],[11]]⟩,
  .single ⟨81,false,36,{2},[[16,23,26],[27]]⟩,
  .two ⟨37,false,0,∅,[[8,11,15,25],[26]]⟩ ⟨54,false,0,∅,[[11,14,18],[15,22]]⟩,
  .single ⟨31,false,0,{6},[[12,19,23,26],[]]⟩,
  .two ⟨40,true,0,∅,[[5,19,23,26],[1]]⟩ ⟨52,true,0,{3},[[7,17,21],[]]⟩,
  .two ⟨35,true,41,{0},[[14,18,21],[]]⟩ ⟨54,false,0,∅,[[7,18],[8,22]]⟩,
  .single ⟨34,true,0,{13},[[3,17,20],[]]⟩,
  .two ⟨28,false,0,{3},[[6,9,23,27]]⟩ ⟨28,true,0,{7},[[14,25],[11]]⟩,
  .single ⟨28,false,0,{3},[[2,9,16,27]]⟩,
  .single ⟨53,false,0,{0},[[3,17,20],[7]]⟩,
  .two ⟨37,false,0,{15},[[11],[26]]⟩ ⟨37,true,0,{13},[[2,6,23],[]]⟩,
  .single ⟨76,false,0,∅,[[21,25],[22]]⟩,
  .single ⟨47,false,0,{15},[[4,18,21,25],[0]]⟩,
  .single ⟨53,false,0,{11},[[3,17,20],[7]]⟩,
  .single ⟨28,false,0,{13},[[2,27],[]]⟩,
  .single ⟨65,false,0,{0},[[14,24],[]]⟩,
  .single ⟨37,false,0,{16},[[8,11,15,22,25],[]]⟩,
  .single ⟨34,false,0,∅,[[1,12,22,26],[]]⟩,
  .single ⟨28,false,0,∅,[[2,6,16],[]]⟩,
  .single ⟨47,true,0,{9},[[5,23,26],[22]]⟩,
  .single ⟨61,true,0,∅,[[12,19]]⟩,
  .single ⟨35,true,0,{14},[[0,11,42,102,21],[]]⟩,
  .single ⟨62,false,0,∅,[[11,102,21],[22]]⟩,
  .single ⟨39,false,0,{17},[[10,129,24,27],[]]⟩,
  .single ⟨40,false,0,{19},[[0,7,11,21,25],[]]⟩,
  .single ⟨40,false,0,{19},[[0,7,11,21,25],[]]⟩,
  .two ⟨53,false,0,∅,[[17,20],[21]]⟩ ⟨53,true,0,∅,[[4,18,22],[]]⟩,
  .single ⟨30,true,0,∅,[[6,9,16,27]]⟩,
  .single ⟨40,true,0,{19},[[5,9,26],[]]⟩,
  .single ⟨32,false,0,∅,[[6,24,27],[]]⟩,
  .single ⟨32,false,0,∅,[[6,24,27],[]]⟩,
  .single ⟨32,false,0,{7},[[6,24,27],[]]⟩,
  .single ⟨36,false,0,{7},[[14,17,21],[18]]⟩,
  .single ⟨50,false,0,{17},[[3,10,14],[]]⟩,
  .single ⟨78,false,0,∅,[[6,16,27],[]]⟩,
  .single ⟨32,false,0,{7},[[6,20,24]]⟩,
  .single ⟨82,false,0,{7},[[3,27],[0]]⟩,
  .single ⟨46,false,0,{3},[[13,24],[0,21]]⟩,
  .single ⟨38,false,0,{13},[[5,12,16,26],[]]⟩,
  .single ⟨83,false,76,∅,[[0,25],[8]]⟩,
  .single ⟨42,false,0,∅,[[6,132,23,27],[]]⟩,
  .single ⟨31,false,0,{20},[[5,23,26],[]]⟩,
  .single ⟨30,false,0,∅,[[11,22,25],[131]]⟩,
  .two ⟨29,false,0,∅,[[0,3,17]]⟩ ⟨33,false,0,{15},[[0,14,25]]⟩,
  .single ⟨36,false,0,∅,[[10,14,24],[7]]⟩,
  .single ⟨61,false,0,{21},[[17,27],[]]⟩,
  .single ⟨79,true,67,∅,[[9,13,20,27]]⟩,
  .single ⟨42,false,0,{0},[[6,23,27],[]]⟩,
  .single ⟨67,false,0,{4},[[5,16],[26]]⟩,
  .two ⟨58,false,0,{12},[[14],[25]]⟩ ⟨58,true,0,∅,[[6,9,16,20,23,27]]⟩,
  .single ⟨69,false,0,∅,[[11,18,21],[]]⟩,
  .single ⟨42,false,0,{21},[[2,16,23,27],[]]⟩,
  .two ⟨42,false,0,{21},[[2,6,20,23,27]]⟩ ⟨53,false,0,{21},[[10,20],[14]]⟩,
  .single ⟨64,false,0,{3},[[9,13],[]]⟩,
  .single ⟨70,true,0,{21},[[0,25],[10]]⟩,
  .single ⟨33,false,0,{21},[[0,77,25],[]]⟩,
  .single ⟨61,true,0,∅,[[2,16,19,26]]⟩,
  .two ⟨43,false,0,∅,[[3,14],[4,21]]⟩ ⟨43,true,0,{12},[[5,8,22],[]]⟩,
  .two ⟨34,true,0,∅,[[3,13,20],[]]⟩ ⟨43,false,0,∅,[[0,21,24],[25]]⟩,
  .two ⟨34,false,0,∅,[[12,22,26],[]]⟩ ⟨34,true,0,{13},[[3,97,20],[]]⟩,
  .two ⟨38,true,0,∅,[[3,14,24],[]]⟩ ⟨43,false,0,∅,[[0,24],[]]⟩,
  .single ⟨34,false,0,∅,[[12,15],[]]⟩,
  .two ⟨43,false,0,∅,[[0,24],[]]⟩ ⟨43,true,0,∅,[[8,22,26],[11]]⟩,
  .two ⟨43,true,0,{4},[[8,22,26],[11]]⟩ ⟨53,true,0,{4},[[15,18,22],[]]⟩,
  .single ⟨65,false,0,{6},[[0,10,14,24]]⟩,
  .single ⟨78,false,0,∅,[[6,23],[]]⟩,
  .single ⟨41,false,0,{0},[[1,22,26],[16]]⟩,
  .single ⟨41,false,0,{0},[[1,22,26],[16]]⟩,
  .single ⟨49,false,0,∅,[[9,16,20],[23]]⟩,
  .single ⟨73,false,0,∅,[[8,18],[]]⟩,
  .two ⟨34,false,0,∅,[[8,12,22,26],[]]⟩ ⟨41,false,0,∅,[[1,8,12,19,26],[]]⟩,
  .two ⟨34,false,0,∅,[[1,8,12,22],[]]⟩ ⟨41,false,0,∅,[[1,8,12,19,26],[]]⟩,
  .single ⟨56,true,44,∅,[[4,14,18]]⟩,
  .two ⟨28,false,0,{24},[[2,27],[]]⟩ ⟨28,true,0,∅,[[7,14,18,25],[10]]⟩,
  .single ⟨39,true,0,{18},[[4,22,25],[]]⟩,
  .single ⟨39,true,0,{18},[[4,22,25],[]]⟩,
  .single ⟨39,true,0,{18},[[4,22,25],[]]⟩,
  .single ⟨41,false,0,{19},[[8,12,26],[9]]⟩,
  .single ⟨34,false,0,∅,[[5,12,15,22,26],[]]⟩,
  .single ⟨51,false,0,{12},[[1,18],[]]⟩,
  .single ⟨34,false,0,∅,[[5,8,15,22,26],[]]⟩,
  .single ⟨34,false,0,∅,[[5,8,15,22,26],[]]⟩,
  .single ⟨51,false,0,∅,[[1,18],[]]⟩,
  .two ⟨77,false,0,∅,[[5,8,22,26]]⟩ ⟨77,true,0,{14},[[0,4,7]]⟩,
  .single ⟨42,false,0,∅,[[6,16,23],[]]⟩,
  .single ⟨61,false,0,∅,[[17,27],[]]⟩,
  .two ⟨31,false,0,∅,[[2,5,23,26],[]]⟩ ⟨67,false,0,∅,[[5,9,12,19]]⟩,
  .two ⟨33,false,0,∅,[[0,4,25],[]]⟩ ⟨33,true,0,∅,[[12,23],[1,15]]⟩,
  .single ⟨45,false,0,{24},[[2,5,16]]⟩,
  .two ⟨31,false,0,{23},[[2,5,9,19]]⟩ ⟨41,false,0,{23},[[1,8,12,22,26]]⟩,
  .single ⟨65,false,0,{7},[[3,14],[]]⟩,
  .single ⟨76,false,0,∅,[[4,25],[]]⟩,
  .single ⟨30,false,0,{22},[[162,25],[1]]⟩,
  .two ⟨58,true,0,∅,[[9,13,16,23,27]]⟩ ⟨68,false,0,∅,[[3,13],[]]⟩,
  .single ⟨35,false,0,{1},[[2,13,23,27],[]]⟩,
  .single ⟨35,false,0,{1},[[2,13,23,27],[]]⟩,
  .single ⟨68,true,0,{1},[[2,5,23,26]]⟩,
  .two ⟨34,false,0,∅,[[5,8,15,22,26]]⟩ ⟨56,false,0,{25},[[1,12,19,22]]⟩,
  .single ⟨50,false,0,{9},[[3,10,14],[4,24]]⟩,
  .single ⟨50,false,0,{18},[[3,14,17],[]]⟩,
  .two ⟨48,false,0,∅,[[5,19,22,26]]⟩ ⟨48,true,0,∅,[[97,125,153,17,27],[9]]⟩,
  .single ⟨65,false,0,{18},[[14,24],[]]⟩,
  .single ⟨43,false,0,{25},[[17,21],[10]]⟩,
  .single ⟨83,true,0,∅,[[17,20],[]]⟩,
  .single ⟨28,false,0,{24},[[2,27],[]]⟩,
  .single ⟨67,false,0,{24},[[5,16],[]]⟩,
  .two ⟨35,false,0,{24},[[2,9,13,23,27]]⟩ ⟨35,true,0,∅,[[14,18,21],[3]]⟩,
  .single ⟨37,true,36,{2},[[16,20,23],[]]⟩,
  .single ⟨51,false,0,∅,[[4,8,18],[]]⟩,
  .single ⟨69,false,0,{8},[[18,21],[]]⟩,
  .two ⟨30,false,0,{5},[[4,11,22],[]]⟩ ⟨30,true,0,{3},[[9,16,27],[19]]⟩,
  .single ⟨48,false,0,{10},[[5,22],[23]]⟩,
  .two ⟨46,false,0,∅,[[13,20,24],[7]]⟩ ⟨46,true,0,∅,[[4,15,22,25],[]]⟩,
  .two ⟨46,false,0,{21},[[20,24],[7]]⟩ ⟨46,true,0,∅,[[4,15,22,25],[]]⟩,
  .single ⟨81,false,0,∅,[[2,5,12,16,19,23]]⟩,
  .single ⟨66,false,0,{15},[[1,25],[]]⟩,
  .single ⟨66,false,0,{15},[[1,11],[]]⟩,
  .single ⟨44,false,0,∅,[[1,22,25],[]]⟩,
  .single ⟨44,false,0,∅,[[11,22,25],[12]]⟩,
  .single ⟨44,false,0,∅,[[11,18,22,25],[]]⟩,
  .single ⟨45,true,0,{25},[[3,14,21,24],[6]]⟩,
  .single ⟨46,true,0,{25},[[4,22],[]]⟩,
  .single ⟨46,true,0,{25},[[11,22],[]]⟩,
  .two ⟨64,false,0,∅,[[9,13,16,20,23]]⟩ ⟨64,true,0,∅,[[15,19],[]]⟩,
  .single ⟨47,false,0,{8},[[7,21,25],[]]⟩,
  .single ⟨30,false,0,{27},[[22,25],[12]]⟩,
  .single ⟨51,false,0,∅,[[15,18],[25]]⟩,
  .single ⟨57,false,0,∅,[[20,23],[24]]⟩,
  .single ⟨33,false,0,{4},[[21],[22]]⟩,
  .single ⟨28,false,0,{27},[[2,13,55],[]]⟩,
  .single ⟨72,true,0,{27},[[23,167],[12,19]]⟩,
  .single ⟨47,true,0,{5},[[2,12,16,26],[]]⟩,
  .single ⟨61,false,0,∅,[[6,13,17],[]]⟩,
  .two ⟨32,false,0,∅,[[6,20,24,83]]⟩ ⟨32,true,0,{11},[[8,151,18,25],[]]⟩,
  .two ⟨31,false,0,{11},[[12,23],[13]]⟩ ⟨31,true,0,{11},[[10,14,17],[13]]⟩,
  .single ⟨48,false,0,{5},[[1,22,26],[]]⟩,
  .single ⟨41,false,0,{27},[[1,12,19,22],[]]⟩,
  .single ⟨48,false,0,{27},[[1,22,26],[]]⟩,
  .single ⟨48,true,0,{27},[[10,13,24],[9]]⟩,
  .single ⟨48,true,0,{27},[[10,13,24],[9]]⟩,
  .single ⟨48,true,0,{27},[[10,13,24],[9]]⟩,
  .single ⟨39,false,0,{27},[[6,13,20,24],[]]⟩,
  .single ⟨63,false,0,{9},[[1,5,8,22]]⟩,
  .single ⟨63,false,0,{9},[[1,5,8,22]]⟩,
  .single ⟨41,false,0,{12},[[1,19,22],[2]]⟩,
  .two ⟨43,false,0,∅,[[0,14,24],[]]⟩ ⟨43,true,0,∅,[[1,19,22],[]]⟩,
  .single ⟨58,false,0,{27},[[7,14,17],[]]⟩,
  .two ⟨30,false,0,∅,[[1,22,25],[11]]⟩ ⟨48,false,0,{23},[[5,15],[]]⟩,
  .single ⟨82,true,55,∅,[[5,121,16],[]]⟩,
  .single ⟨58,true,0,∅,[[9,13,16,20]]⟩,
  .single ⟨58,true,0,∅,[[9,13,16,20]]⟩,
  .single ⟨52,false,0,∅,[[12,16,19],[26]]⟩,
  .single ⟨41,false,0,∅,[[8,12,19,22],[]]⟩,
  .two ⟨47,false,0,∅,[[4,7,18,21]]⟩ ⟨51,false,0,{26},[[15,18],[25]]⟩,
  .single ⟨57,false,0,{26},[[2,13,20,23]]⟩,
  .single ⟨47,false,0,∅,[[7,14,18],[8]]⟩,
  .single ⟨60,true,0,∅,[[11,18,22],[7]]⟩]

def part (i : ℕ) := (finalCases.drop (i*14)).take 14
def batch (i : ℕ) := verify (part i) ((tickets.drop (i*14)).take 14)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked0 : batch 0 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked1 : batch 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked2 : batch 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked3 : batch 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked4 : batch 4 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked5 : batch 5 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked6 : batch 6 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked7 : batch 7 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked8 : batch 8 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked9 : batch 9 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked10 : batch 10 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
lemma checked11 : batch 11 = true := by decide +kernel

lemma checked : ∀ i ∈ List.range 12, batch i = true := by
  intro i hi
  have q := List.mem_range.mp hi
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma partitionCases : (List.range 12).flatMap part = finalCases := by rfl

end Post

theorem scalarFour {f : ℕ → ℕ} {L : Block} {H : Family} (g : State f L H)
    (m : (par ∩ L).card = 4) (q : ∃ z ∈ finalCases, par ∩ L = z.1 ∧
      (∀ a ∈ z.2, Valid L H a) ∧ L = z.1 ∪ z.2.toFinset.biUnion Alt.arms) : False := by
  obtain ⟨z,i,k,h,e⟩ := q
  rw [← Post.partitionCases,List.mem_flatMap] at i
  obtain ⟨j,hj,mem⟩ := i
  exact Post.sound g (core g m) (Post.checked j hj) mem ⟨k,h,e⟩

end TapeRigidity.JD04.FourPlan
end

end

/- Known -/
section

/- The search is insensitive to the order of the four missing
   parents and of the selected options. The two bitmaps record
   these sets exactly. Decoding the reference list in order gives
   the cases already excluded by the scalar calculation. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan

def referencePlans : List (List ℕ × List ℕ) := [
  ([0,4,5,7],[347,191,204,209,378,29]),
  ([0,4,5,7],[347,204,209,211,62]),
  ([1,5,7,9],[171,191,363,209,213,384]),
  ([2,7,8,9],[357,191,212,213,390,48]),
  ([2,5,6,11],[168,348,206,382,215,31]),
  ([6,7,10,11],[360,368,369,211,214,215]),
  ([6,9,10,11],[169,348,359,195,369,214]),
  ([6,9,10,11],[169,193,368,215,115]),
  ([0,4,6,12],[169,339,383,390,117]),
  ([1,3,9,12],[189,361,370,207,213,382]),
  ([2,4,10,12],[344,361,383,216,386,44]),
  ([4,5,10,12],[174,347,189,194,379,30]),
  ([2,8,10,12],[189,192,214,389,60]),
  ([2,3,7,13],[172,345,190,362,211,382]),
  ([4,6,7,13],[339,346,208,210,211,5]),
  ([3,6,11,13],[348,190,360,362,382,215]),
  ([0,1,12,13],[343,302,362,380,216]),
  ([2,9,13,14],[172,342,184,190,360,369]),
  ([3,5,7,15],[336,185,191,363,209,382]),
  ([3,6,11,15],[336,169,173,215,387,26]),
  ([0,11,12,15],[185,361,195,216,387,3]),
  ([3,4,13,15],[345,190,198,207,208,382]),
  ([7,10,13,15],[191,365,198,210,384,33]),
  ([5,7,14,15],[184,355,191,209,384,21]),
  ([11,12,14,15],[361,197,198,216,387,37]),
  ([10,13,14,15],[336,197,214,387,391,47]),
  ([0,4,6,16],[350,186,203,204,373,208]),
  ([3,5,12,16],[345,186,207,209,77]),
  ([8,13,14,16],[342,192,366,199,389,45]),
  ([4,9,15,17],[336,187,193,386,387,1]),
  ([2,4,9,18],[355,305,371,206,21]),
  ([2,9,11,18],[284,188,193,369,15]),
  ([1,13,14,18],[343,344,201,205,390,2]),
  ([1,13,14,18],[184,361,201,370,205,20]),
  ([4,7,17,18],[174,347,188,191,390,13]),
  ([1,6,8,19],[348,182,192,205,379,391]),
  ([1,6,8,19],[348,182,192,205,391,43]),
  ([0,11,12,19],[170,182,361,195,369,216]),
  ([5,8,13,19],[168,338,190,192,389,4]),
  ([1,6,14,19],[348,184,203,379,386,30]),
  ([7,11,14,19],[340,195,197,369,211,385]),
  ([7,11,14,19],[340,195,197,369,211,49]),
  ([7,11,14,19],[340,195,197,369,385,43]),
  ([2,7,15,19],[344,182,185,303,11]),
  ([4,9,17,19],[182,358,305,391,7]),
  ([9,14,17,19],[193,197,200,371,386,55]),
  ([7,10,18,19],[340,182,191,194,201,36]),
  ([5,6,7,20],[169,339,191,209,385,390]),
  ([3,5,8,20],[345,354,254,212,385,35]),
  ([4,13,14,20],[174,346,183,360,364,55]),
  ([3,7,15,20],[173,191,365,198,391,47]),
  ([1,4,18,20],[350,183,201,205,208,38]),
  ([10,13,18,20],[339,194,368,210,387,45]),
  ([1,6,19,20],[338,171,182,203,385,17]),
  ([15,16,19,20],[337,341,202,385,387,391]),
  ([1,9,12,21],[171,344,193,216,218,2]),
  ([7,11,12,21],[177,191,195,369,216,42]),
  ([11,12,14,21],[197,215,216,218,387,2]),
  ([0,2,10,22],[172,350,379,219,115]),
  ([4,6,12,22],[169,178,189,375,383,25]),
  ([8,12,18,22],[189,366,201,370,212,219]),
  ([8,17,20,22],[290,183,377,212,27]),
  ([3,9,21,22],[173,178,350,193,363,365]),
  ([9,12,21,22],[350,361,367,370,372,213]),
  ([3,16,21,22],[177,372,377,219,74]),
  ([9,17,21,22],[356,367,200,372,378,7]),
  ([12,20,21,22],[341,295,372,380,29]),
  ([9,10,11,23],[195,369,213,214,220,6]),
  ([6,11,12,23],[169,351,369,374,215,220]),
  ([5,12,14,23],[342,179,351,184,189,374]),
  ([7,13,14,23],[342,179,184,364,374,211]),
  ([4,9,17,23],[346,351,187,358,305]),
  ([9,10,17,23],[342,179,193,200,214,1]),
  ([4,9,18,23],[174,351,358,193,201,390]),
  ([4,12,21,23],[351,361,372,374,383,216]),
  ([6,7,22,23],[178,373,378,211,220,55]),
  ([2,3,7,24],[172,207,211,386,221,42]),
  ([0,2,8,24],[180,349,363,206,375,381]),
  ([0,2,8,24],[180,349,206,375,381,27]),
  ([3,7,8,24],[173,357,365,386,221,42]),
  ([1,2,12,24],[171,381,216,221,135]),
  ([0,2,14,24],[342,349,184,206,375,379]),
  ([0,2,14,24],[342,349,352,206,375,379]),
  ([10,13,16,24],[180,190,194,364,387,2]),
  ([6,15,16,24],[336,169,180,185,186,387]),
  ([5,7,18,24],[280,347,383,221,390]),
  ([5,7,18,24],[280,347,221,390,47]),
  ([5,15,18,24],[347,180,185,209,390,21]),
  ([1,6,19,24],[180,349,352,203,379,30]),
  ([2,9,20,24],[342,196,206,213,385,14]),
  ([8,12,20,24],[189,359,196,212,221,10]),
  ([12,14,20,24],[342,184,189,386,221,390]),
  ([12,14,20,24],[342,184,189,386,221,54]),
  ([12,15,20,24],[297,189,359,196,54]),
  ([14,18,20,24],[183,184,201,385,386,221]),
  ([0,17,21,24],[170,177,180,350,187,23]),
  ([11,19,21,24],[195,369,202,218,221,18]),
  ([18,20,21,24],[339,177,180,196,375,390]),
  ([20,21,22,24],[341,177,350,295,352]),
  ([8,12,23,24],[179,353,374,212,216,26]),
  ([0,18,23,24],[339,349,204,374,379,221]),
  ([7,18,23,24],[291,180,373,390,50]),
  ([8,22,23,24],[178,212,384,221,67]),
  ([12,22,23,24],[338,179,352,370,216,17]),
  ([6,7,8,25],[281,191,366,376,222]),
  ([1,3,9,25],[343,181,207,376,378,213]),
  ([1,3,9,25],[343,181,207,376,213,42]),
  ([1,3,9,25],[181,207,376,378,213,7]),
  ([3,13,14,25],[342,184,353,364,207,376]),
  ([1,9,17,25],[358,376,379,380,69]),
  ([9,18,19,25],[182,188,358,369,222,39]),
  ([4,13,21,25],[286,356,364,372,222]),
  ([2,18,22,25],[172,344,181,373,219,27]),
  ([11,12,23,25],[351,364,215,216,220,14]),
  ([3,13,24,25],[173,180,190,222,391,42]),
  ([13,16,24,25],[336,199,210,387,222,45]),
  ([12,20,24,25],[189,196,375,380,222,31]),
  ([1,22,24,25],[343,178,180,181,352,353]),
  ([2,3,8,26],[175,345,304,383,12]),
  ([2,10,15,26],[175,185,359,388,115]),
  ([1,8,16,26],[338,175,186,205,377,4]),
  ([3,5,17,26],[168,338,175,345,354,377]),
  ([3,10,21,26],[173,342,177,356,223,44]),
  ([14,19,21,26],[184,354,356,202,218,223]),
  ([14,19,21,26],[184,354,356,202,386,223]),
  ([10,20,22,26],[196,214,219,389,223,47]),
  ([15,17,23,26],[175,187,374,220,389,46]),
  ([15,17,23,26],[175,187,374,388,389,46]),
  ([2,12,24,26],[172,352,216,221,223,22]),
  ([4,19,24,26],[175,352,375,221,70]),
  ([5,23,24,26],[168,175,179,352,221,22]),
  ([7,13,25,26],[353,365,369,211,131]),
  ([13,14,25,26],[287,353,354,360,19]),
  ([17,21,25,26],[181,354,299,388,44]),
  ([21,22,25,26],[175,177,178,181,372,376]),
  ([0,8,9,27],[170,355,358,192,371,4]),
  ([0,8,9,27],[338,355,358,192,371,4]),
  ([0,8,9,27],[282,359,212,217,18]),
  ([7,8,11,27],[365,212,215,384,217,33]),
  ([2,4,15,27],[341,185,355,206,217,0]),
  ([7,11,15,27],[336,191,365,215,390,46]),
  ([1,2,17,27],[343,187,205,206,380,12]),
  ([0,5,18,27],[337,355,300,371,16]),
  ([0,8,19,27],[170,369,371,212,217,39]),
  ([10,11,19,27],[340,182,359,194,369,217]),
  ([11,18,19,27],[339,340,176,182,188,371]),
  ([2,5,21,27],[172,176,356,380,218,31]),
  ([2,8,21,27],[177,349,356,371,206,212]),
  ([2,8,21,27],[177,356,371,206,212,13]),
  ([2,8,21,27],[355,356,192,362,381,218]),
  ([2,8,21,27],[355,356,192,362,381,50]),
  ([2,8,21,27],[355,356,192,381,218,26]),
  ([5,8,21,27],[347,356,192,371,218,29]),
  ([9,12,21,27],[176,193,371,378,216,218]),
  ([9,12,21,27],[176,193,371,216,218,42]),
  ([9,12,21,27],[349,371,213,216,64]),
  ([8,18,23,27],[291,351,366,212,217]),
  ([8,18,23,27],[291,366,212,217,15]),
  ([17,21,23,27],[338,176,177,187,356,374]),
  ([9,19,24,27],[176,292,213,390,46]),
  ([6,8,25,27],[281,181,366,217,24]),
  ([6,8,25,27],[181,192,366,217,57]),
  ([10,13,25,27],[176,353,360,259,210,11]),
  ([0,9,26,27],[170,175,349,193,217,42]),
  ([3,10,26,27],[173,345,355,359,368,217]),
  ([7,15,26,27],[344,191,365,377,217,10]),
  ([21,22,26,27],[177,350,355,384,219,33]),
  ([1,25,26,27],[176,181,368,205,380,18])]

def planKey (u : List ℕ × List ℕ) := (bitmap u.1,bitmap u.2)

def known (P A : List ℕ) : Bool :=
  (referencePlans.map planKey).contains (bitmap P,bitmap A)

def decodePlan (u : List ℕ × List ℕ) : Block × List Alt :=
  (u.1.toFinset,u.2.map (choice u.1.toFinset))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
lemma decode_reference : referencePlans.map decodePlan = finalCases := by decide +kernel

lemma bitmap_mem {A B : List ℕ} (h : bitmap A = bitmap B) (x : ℕ) : x ∈ A ↔ x ∈ B := by
  rw [← from_bits,← from_bits,h]

variable {f : ℕ → ℕ} {L : Block} {H : Family} {P A : List ℕ}

theorem known_false (g : State f L H) (c : FourPlan.Core f L) (ep : P.toFinset = par ∩ L)
    (ea : (A.map (choice (par ∩ L))).toFinset.biUnion FourPlan.Alt.arms = broken L)
    (v : ∀ n ∈ A, n < 392 ∧ FourPlan.Valid L H (choice (par ∩ L) n))
    (kn : known P A = true) : False := by
  unfold known at kn
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp kn)
  have hp : bitmap u.1 = bitmap P := congrArg Prod.fst eq
  have ha : bitmap u.2 = bitmap A := congrArg Prod.snd eq
  have k : u.1.toFinset = par ∩ L := by
    rw [← ep]
    ext i
    simp only [List.mem_toFinset,bitmap_mem hp]
  have e : (u.2.map (choice (par ∩ L))).toFinset =
      (A.map (choice (par ∩ L))).toFinset := by
    ext a
    simp only [List.mem_toFinset,List.mem_map,bitmap_mem ha]
  refine scalarFour g c.m ⟨decodePlan u,?_,k.symm,?_,?_⟩
  · rw [← decode_reference]
    exact List.mem_map.mpr ⟨u,hu,rfl⟩
  · dsimp only [decodePlan]
    rw [k]
    intro a m
    obtain ⟨n,h,rfl⟩ := List.mem_map.mp m
    exact (v _ ((bitmap_mem ha n).mp h)).2
  · dsimp only [decodePlan]
    rw [k,e,ea]
    exact c.losses

end TapeRigidity.JD04.Scan
end

end

/- Leaf -/
section

/- Choose one index per option. A complete list of indices recovers
   all six missing arms, so the stripe tests hold for any ordering.
   Every accepted leaf must then be among the excluded plans. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan

variable {f : ℕ → ℕ} {L : Block} {H : Family} {S : Finset Alt} {P A : List ℕ}

theorem planNumbers (s : Plan L H S) :
    ∃ B : Finset ℕ, (∀ n ∈ B, n < 392) ∧ B.image (choice (par ∩ L)) = S ∧
      Set.InjOn (choice (par ∩ L)) (↑B : Set ℕ) ∧ ∑ n ∈ B, (atoms n).length = 6 := by
  have all (a : Alt) : ∃ n, a ∈ S → n < 392 ∧ choice (par ∩ L) n = a := by
    by_cases h : a ∈ S
    · obtain ⟨n,lt,e⟩ := encode (s.valid a h).shape
      exact ⟨n,fun _ => ⟨lt,e⟩⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose r hr using all
  let B := S.image r
  have imageEq : B.image (choice (par ∩ L)) = S := by
    ext a
    constructor
    · intro h
      obtain ⟨n,m,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp m
      rw [(hr u hu).2]
      exact hu
    · intro h
      exact mem_image.mpr ⟨r a,mem_image_of_mem r h,(hr a h).2⟩
  have inj : Set.InjOn (choice (par ∩ L)) (↑B : Set ℕ) := by
    intro m hm n hn e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    rw [(hr a ha).2,(hr b hb).2] at e
    exact congrArg r e
  refine ⟨B,?_,imageEq,inj,?_⟩
  · intro n h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (hr u hu).1
  · calc
      _ = ∑ n ∈ B, (choice (par ∩ L) n).arms.card :=
        sum_congr rfl (fun n _ => atoms_len _ n)
      _ = ∑ a ∈ B.image (choice (par ∩ L)), a.arms.card := by rw [sum_image inj]
      _ = 6 := by rw [imageEq,s.count]

lemma flatAtoms (K : Block) (A : List ℕ) :
    (A.flatMap atoms).toFinset = (A.map (choice K)).toFinset.biUnion Alt.arms := by
  ext i
  simp only [List.mem_toFinset,List.mem_flatMap,mem_biUnion,List.mem_map]
  constructor
  · rintro ⟨n,h,m⟩
    exact ⟨choice K n,⟨n,h,rfl⟩,by rw [← atoms_eq];exact List.mem_toFinset.mpr m⟩
  · rintro ⟨a,⟨n,h,rfl⟩,m⟩
    rw [← atoms_eq] at m
    exact ⟨n,h,List.mem_toFinset.mp m⟩

def leaf (P A : List ℕ) : Bool :=
  let l := P ++ A.flatMap atoms
  let M := charges P A
  !(Stripe.goodLoss l M) || !(Stripe.exactLoss l M) || known P A

theorem leaf_false (g : State f L H) (c : FourPlan.Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4)
    (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (cover : (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L)
    (total : (A.flatMap atoms).length = 6) (t : leaf P A = true) : False := by
  have len : (P ++ A.flatMap atoms).length = 10 := by rw [List.length_append,np,total]
  have e : (P ++ A.flatMap atoms).toFinset = L := by
    rw [List.toFinset_append,ep,flatAtoms (par ∩ L),cover]
    exact c.losses.symm
  have hm := charges_valid g c ep np v len
  have good := Stripe.goodLoss_true g c e len hm
  have exactHit := Stripe.exactLoss_true g c e len hm
  exact known_false g c ep cover v (by simpa [leaf,good,exactHit] using t)

end TapeRigidity.JD04.Scan
end

end
