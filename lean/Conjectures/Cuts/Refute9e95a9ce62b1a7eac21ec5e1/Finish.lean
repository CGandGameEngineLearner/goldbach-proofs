import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Certified
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Leaf
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Walk

/- Quick -/
section

/- A packed variant of the split equalities. Each of 392 slots
   stores one size bit and three five-bit fields. The first two
   fields reference the parent or arm colors to compare. The third
   is one plus the second parent, or zero for a single comparison. -/
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe Matching

namespace Quick

def mask (j : ℕ) := Nat.mod (Nat.shiftRight
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  (Nat.mul 1024 j)) (2^1024)

def token (n : ℕ) := Nat.mod (Nat.shiftRight
  0x97358f3387317f2faf2da72b9f3727191f1717150f133f11370f2f1b5f0b57094f07470577036f01670dcf27c725bf23b721e71fdf1dd7293f1737152f1327111f0f171b0f19e725df23d721cf1fc71dbf29b727af33a7319f2f972d8f2b87377f3577096f0767055f0357014f0d470b05c60584054206c0068c064a0608041403d20390050e04da049804560270022e01ec036a033602f402b200a20060001e019c0168012600e402b20270022e01ec036a033602f4060805c60584054206c0068c064a00e400a20060001e019c016801260456041403d20390050e04da0498073407320730072e072c072a073607180716071407120710070e071a070a07080706070407020700070c0726072407220720071e071c07280716071407120710070e071a0718072407220720071e071c0728072607320730072e072c072a0736073407080706070407020700070c070a07630761075f075d0769076707650747074507430741074d074b0749075507530751074f075b075907570771076f076d076b077707750773074d074b074907470745074307410777077507730771076f076d076b07690767076507630761075f075d075b07590757075507530751074f073507330731072f072d072b073707190717071507130711070f071b070b07090707070507030701070d0727072507230721071f071d07290717071507130711070f071b0719072507230721071f071d0729072707330731072f072d072b0737073507090707070507030701070d070b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  (Nat.mul 16 n)) 65536

def digit (p x : ℕ) := Nat.shiftLeft x (Nat.mul 3 p)
def read (z p : ℕ) := Nat.land (Nat.shiftRight z (Nat.mul 3 p)) 7

def indices : List ℕ → ℕ
  | [a,b,c,d] => Nat.lor (Nat.lor (digit a 1) (digit b 2)) (Nat.lor (digit c 3) (digit d 4))
  | _ => 0

def parent (z x : ℕ) := mask (Nat.mod (Nat.add 4 (read z x)) 5)

def cost (v : ℕ) := Nat.add 1 (Nat.mod v 2)
def left (v : ℕ) := Nat.mod (Nat.shiftRight v 1) 32
def right (v : ℕ) := Nat.mod (Nat.shiftRight v 6) 32
def extra (v : ℕ) := Nat.shiftRight v 11

def line (z s v : ℕ) :=
  let a := parent z (left v)
  let b := right v
  let c := extra v
  let fst := Nat.xor a (bif Nat.ble 28 b then mask (Nat.add s (Nat.sub b 28)) else parent z b)
  bif Nat.beq c 0 then fst else Nat.lor fst (Nat.xor (parent z (Nat.sub c 1)) (mask (Nat.add s 1)))

def stream (z s : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: A => let v := token n; Nat.lor (line z s v) (stream z (Nat.add s (cost v)) A)

def reference (n : ℕ) : ℕ × ℕ × ℕ :=
  let i := n % 56 + 28
  match n / 56 with
  | 1 | 3 => (near i,28,0)
  | 2 => (near (mate i),29,0)
  | 4 => (base (base i+28),base (base i+56),0)
  | 5 => (near i,28,near (mate i)+1)
  | _ => (0,0,0)

set_option maxHeartbeats 8000000 in
lemma checked : ∀ n ∈ range 392,
    (left (token n),right (token n),extra (token n)) = reference n ∧
    cost (token n) = (atoms n).length := by decide +kernel

lemma masks : ∀ j ∈ range 12, mask j = perm j := by decide +kernel

lemma read_digit (p q x : ℕ) (hx : x < 8) : read (digit p x) q = if p = q then x else 0 := by
  change (x <<< (3*p)) >>> (3*q) &&& (2^3-1) = _
  by_cases h : p = q
  · subst p
    rw [ite_eq_left rfl,Nat.shiftLeft_shiftRight,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hx]
  rw [ite_eq_right h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
  by_cases a : i < 3
  · by_cases b : 3*p ≤ 3*q+i
    · have z : x < 2^(3*q+i-3*p) := lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ _ by omega))
      simp [Nat.testBit_lt_two_pow z]
    · simp [b]
  · simp [a]

lemma read_or (y z p : ℕ) : read (y ||| z) p = read y p ||| read z p := by
  unfold read
  exact (congrArg (fun a => a &&& 7) (Nat.shiftRight_or_distrib (a := y) (b := z)
    (i := 3*p))).trans (Nat.and_or_distrib_right _ _ _)

variable {P A : List ℕ} {n s : ℕ}

lemma parent_eq (np : P.length = 4) (nd : P.Nodup) (x : ℕ) :
    parent (indices P) x = perm (P.idxOf x) := by
  have small : P.idxOf x < 12 := by have := List.idxOf_le_length (l := P) (a := x);omega
  rw [← masks _ (mem_range.mpr small)]
  unfold parent
  congr 1
  rcases P with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨y,P⟩⟩⟩⟩⟩ <;> simp at np
  change (4 + read ((digit a 1 ||| digit b 2) ||| (digit c 3 ||| digit d 4)) x) % 5 = _
  rw [read_or,read_or,read_or,read_digit _ _ 1 (by decide),read_digit _ _ 2 (by decide),
    read_digit _ _ 3 (by decide),read_digit _ _ 4 (by decide)]
  simp at nd
  by_cases ha : a = x
  · subst x
    simp [Ne.symm nd.1.1,Ne.symm nd.1.2.1,Ne.symm nd.1.2.2]
  by_cases hb : b = x
  · subst x
    simp [ha,Ne.symm nd.2.1.1,Ne.symm nd.2.1.2]
  by_cases hc : c = x
  · subst x
    simp [ha,hb,Ne.symm nd.2.2]
  by_cases hd : d = x
  · subst x
    simp [ha,hb,hc]
  simp [ha,hb,hc,hd]

lemma line_eq (np : P.length = 4) (nd : P.Nodup) (hn : n < 392) (hs : s < 10) :
    line (indices P) s (token n) = badBits P s n := by
  have e := (checked n (mem_range.mpr hn)).1
  have u := congrArg Prod.fst e
  have v := congrArg (fun z => z.2.1) e
  have w := congrArg (fun z => z.2.2) e
  dsimp only at u v w
  unfold line
  dsimp only
  rw [u,v,w]
  unfold reference badBits
  dsimp only
  have h : n % 56+28 ∈ pairs := mem_Ico.mpr (by omega)
  have z := masks s (mem_range.mpr (by omega))
  have y := masks (s+1) (mem_range.mpr (by omega))
  generalize n % 56 + 28 = i at *
  generalize n / 56 = r
  rcases r with _|(_|(_|(_|(_|(_|r)))))
  · change parent (indices P) 0 ^^^ parent (indices P) 0 = 0
    simp
  · change parent (indices P) (near i) ^^^ mask s = perm s ^^^ perm (P.idxOf (near i))
    rw [parent_eq np nd,z,Nat.xor_comm]
  · change parent (indices P) (near (mate i)) ^^^ mask (s+1) =
      perm (s+1) ^^^ perm (P.idxOf (near (mate i)))
    rw [parent_eq np nd,y,Nat.xor_comm]
  · change parent (indices P) (near i) ^^^ mask s = perm s ^^^ perm (P.idxOf (near i))
    rw [parent_eq np nd,z,Nat.xor_comm]
  · have d := mem_range.mp (baseP h)
    have bp := mem_range.mp (baseP (show base i + 56 ∈ pairs from mem_Ico.mpr (by omega)))
    have eb : Nat.ble 28 (base (base i + 56)) = false :=
      Bool.eq_false_iff.mpr (fun a => (not_le_of_gt bp) (Nat.le_of_ble_eq_true a))
    change parent (indices P) (base (base i + 28)) ^^^
      (bif Nat.ble 28 (base (base i+56)) then mask (s+(base (base i+56)-28))
        else parent (indices P) (base (base i+56))) = mixedBase P i
    rw [eb]
    change parent (indices P) (base (base i + 28)) ^^^ parent (indices P) (base (base i + 56)) =
      mixedBase P i
    rw [parent_eq np nd,parent_eq np nd]
    rfl
  · change (parent (indices P) (near i) ^^^ mask s) |||
      (parent (indices P) (near (mate i)) ^^^ mask (s+1)) =
      (perm s ^^^ perm (P.idxOf (near i))) |||
      (perm (s+1) ^^^ perm (P.idxOf (near (mate i))))
    rw [parent_eq np nd,parent_eq np nd,z,y,Nat.xor_comm (perm (P.idxOf (near i))),
      Nat.xor_comm (perm (P.idxOf (near (mate i))))]
  · change parent (indices P) 0 ^^^ parent (indices P) 0 = 0
    simp

lemma stream_eq (np : P.length = 4) (nd : P.Nodup) (v : ∀ n ∈ A, n < 392)
    (len : s + (A.flatMap atoms).length = 10) :
    stream (indices P) s A = errors P s A := by
  induction A generalizing s with
  | nil => rfl
  | cons n A ih =>
    have hn := v n (List.mem_cons_self ..)
    have pos : 0 < (atoms n).length := by
      unfold atoms
      dsimp only
      split <;> simp
    rw [List.flatMap_cons,List.length_append] at len
    change line (indices P) s (token n) ||| stream (indices P) (s+cost (token n)) A = _
    rw [line_eq np nd hn (by omega),(checked n (mem_range.mpr hn)).2,
      ih (fun i h => v i (List.mem_cons_of_mem _ h)) (by omega)]
    rfl

end Quick

def quickCharges (P A : List ℕ) := Nat.xor (Stripe.one 1024) (Quick.stream (Quick.indices P) 4 A)

theorem quickCharges_valid {f : ℕ → ℕ} {L : Block} {H : Family} {P A : List ℕ}
    (g : State f L H) (c : Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (len : (P ++ A.flatMap atoms).length = 10) (k : ℕ) :
    (quickCharges P A).testBit (assignment f (P ++ A.flatMap atoms) k) = true := by
  have nd : P.Nodup := by
    have h : P.toFinset.card = P.length := by rw [ep,c.m,np]
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (P : Multiset ℕ))).mp h
  have n := len
  rw [List.length_append,np] at n
  rw [quickCharges,Quick.stream_eq np nd (fun i h => (v i h).1) n]
  exact charges_valid g c ep np v len k

end TapeRigidity.JD04.Scan
end

end

/- QuickGood -/
section

/- The action table holds one or two 14-bit signals per option.
   Each is spread across the appropriate assignment mask. The six
   possible arm positions are unrolled so that the same suffixes
   can be reused across many plans. -/
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe

namespace Packed

def action (n : ℕ) :=
  Nat.land (Nat.shiftRight 0x3dad000383500002b500028350003236000148a0003ba200014300003a21000098f000308f00003350001a2700036a20003c1d0000c2d00028050002891000269b0001d3600014b900010120000a0c000001b000328a0003e8f0001224000343c00039a20003236000060c00038a200008b50003c0f00039a70000330000369400025940000a3f000310a00005ad00012b30002a240001c2700032970001c2e0000d3c000229d000209400000b6000062b00003b90001b0a0001e18000389100032b5da53dad965383528fc2b5c42a83516b72364acd48a0cc3ba218ad4300ee7a216c2898f786308fe244335cad5a2702db6a2c8dbc1d1830c2de28a80522d6891f03e69be69dd36e6894b9709d012ca5ca0c70b801b34f328a8a77e8f8251224a89343c52e79a2f07723630b460ca0178a2a2448b59a6fc0f74db9a7ee88330f6b7694e0d65940ad4a3fa0d710ac8d85ad52292b3d0f2a244049c272833297006dc2eca28d3cfa3e29d4892094da880b650c062be8843b9263db0ac23de180cd7891689f2b50003dad000383500002b500028350003236000148a0003ba200014300003a21000098f000308f00003350001a2700036a20003c1d0000c2d00028050002891000269b0001d3600014b900010120000a0c000001b000328a0003e8f0001224000343c00039a20003236000060c00038a200008b50003c0f00039a70000330000369400025940000a3f000310a00005ad00012b30002a240001c2700032970001c2e0000d3c000229d000209400000b6000062b00003b90001b0a0001e18000389100032b50003dad000383500002b500028350003236000148a0003ba200014300003a21000098f000308f00003350001a2700036a20003c1d0000c2d00028050002891000269b0001d3600014b900010120000a0c000001b000328a0003e8f0001224000343c00039a20003236000060c00038a200008b50003c0f00039a70000330000369400025940000a3f000310a00005ad00012b30002a240001c2700032970001c2e0000d3c000229d000209400000b6000062b00003b90001b0a0001e18000389100032b5da53dad965383528fc2b5c42a83516b72364acd48a0cc3ba218ad4300ee7a216c2898f786308fe244335cad5a2702db6a2c8dbc1d1830c2de28a80522d6891f03e69be69dd36e6894b9709d012ca5ca0c70b801b34f328a8a77e8f8251224a89343c52e79a2f07723630b460ca0178a2a2448b59a6fc0f74db9a7ee88330f6b7694e0d65940ad4a3fa0d710ac8d85ad52292b3d0f2a244049c272833297006dc2eca28d3cfa3e29d4892094da880b650c062be8843b9263db0ac23de180cd7891689f2b5da53dad965383528fc2b5c42a83516b72364acd48a0cc3ba218ad4300ee7a216c2898f786308fe244335cad5a2702db6a2c8dbc1d1830c2de28a80522d6891f03e69be69dd36e6894b9709d012ca5ca0c70b801b34f328a8a77e8f8251224a89343c52e79a2f07723630b460ca0178a2a2448b59a6fc0f74db9a7ee88330f6b7694e0d65940ad4a3fa0d710ac8d85ad52292b3d0f2a244049c272833297006dc2eca28d3cfa3e29d4892094da880b650c062be8843b9263db0ac23de180cd7891689f2b50003dad000383500002b500028350003236000148a0003ba200014300003a21000098f000308f00003350001a2700036a20003c1d0000c2d00028050002891000269b0001d3600014b900010120000a0c000001b000328a0003e8f0001224000343c00039a20003236000060c00038a200008b50003c0f00039a70000330000369400025940000a3f000310a00005ad00012b30002a240001c2700032970001c2e0000d3c000229d000209400000b6000062b00003b90001b0a0001e18000389100032b5 (Nat.mul 28 n)) 268435455

def spread (p : ℕ) := Nat.land (Nat.mul p (tiles 1023 14)) (tiles 1024 14)

def first (w : ℕ) := Nat.land w 16383
def second (w : ℕ) := Nat.shiftRight w 14

def contribution (s w : ℕ) := Nat.mul (spread w) (Quick.mask s)

def single (n : ℕ) := Nat.beq (second (action n)) 0

def term (s n : ℕ) :=
  let w := action n
  let a := contribution s (first w)
  bif single n then a else Nat.xor a (contribution (Nat.add s 1) (second w))

def step (s : ℕ) (u v : List ℕ → ℕ) (A : List ℕ) : ℕ :=
  List.casesOn (motive := fun _ => ℕ) A 0 fun n t =>
    Nat.xor (term s n) (bif single n then u t else v t)

def c11 (_ : List ℕ) : ℕ := 0
def c10 (_ : List ℕ) : ℕ := 0
def c9 := step 9 c10 c11
def c8 := step 8 c9 c10
def c7 := step 7 c8 c9
def c6 := step 6 c7 c8
def c5 := step 5 c6 c7
def c4 := step 4 c5 c6

def raw (P A : List ℕ) := Nat.xor (fields 0 P) (c4 A)


def passed (x M : ℕ) : ℕ :=
  let a := Nat.lor x (Nat.shiftRight x 1024)
  let b := Nat.lor a (Nat.shiftRight a 2048)
  let v := Nat.lor b (Nat.shiftRight b 3072)
  Nat.land M (Nat.xor (Nat.land v (one 1024)) (one 1024))

def active (x a : ℕ) :=
  bif Nat.beq (Nat.land a (Quick.mask 0)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 1)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 2)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 3)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 4)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 5)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 6)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 7)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 8)) 0 then false else
  bif Nat.beq (Nat.land a (Quick.mask 9)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 7168)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 8192)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 9216)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 10240)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 11264)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 12288)) 0 then false else
  bif Nat.beq (Nat.land a (Nat.shiftRight x 13312)) 0 then false else
  true

end Packed


def quickGood (P A : List ℕ) (M : ℕ) :=
  let x := Packed.raw P A
  let a := Packed.passed x M
  Packed.active x a

namespace Packed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma action_ok : ∀ n ∈ range 392,
    (atoms n).length = (bif single n then 1 else 2) ∧
    ∀ s ∈ range 10, term s n = fields s (atoms n) := by
  decide +kernel

lemma fields_append (s : ℕ) (P Q : List ℕ) :
    fields s (P ++ Q) = fields s P ^^^ fields (s+P.length) Q := by
  induction P generalizing s with
  | nil => simp [fields]
  | cons p P ih =>
    rw [List.cons_append,fields,fields,ih,Nat.xor_assoc,List.length_cons,
      show s+1+P.length = s+(P.length+1) by omega]

def Fits (s : ℕ) (u : List ℕ → ℕ) : Prop :=
  ∀ A : List ℕ, (∀ n ∈ A, n < 392) → s + (A.flatMap atoms).length = 10 →
    u A = fields s (A.flatMap atoms)

lemma end_fits (s : ℕ) (hs : 10 ≤ s) : Fits s (fun _ => 0) := by
  intro A _ len
  have h : A.flatMap atoms = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [h]
  rfl


lemma step_fits {s : ℕ} {u v : List ℕ → ℕ}
    (hu : Fits (s+1) u) (hv : Fits (s+2) v) : Fits s (step s u v) := by
  rintro (_|⟨n,A⟩) valid len
  · rfl
  have tail (i : ℕ) (h : i ∈ A) := valid i (List.mem_cons_of_mem n h)
  obtain ⟨cost,data⟩ := action_ok n (mem_range.mpr (valid n (List.mem_cons_self ..)))
  rw [List.flatMap_cons,List.length_append,cost] at len
  have small : s < 10 := by cases h : single n <;> rw [h] at len <;> simp at len <;> omega
  rw [List.flatMap_cons,fields_append,cost]
  change term s n ^^^ (bif single n then u A else v A) = _
  rw [data s (mem_range.mpr small)]
  apply congrArg (fun z => fields s (atoms n) ^^^ z)
  cases h : single n
  · rw [h] at len
    exact hv A tail (by change s + (2 + (A.flatMap atoms).length) = 10 at len; omega)
  · rw [h] at len
    exact hu A tail (by change s + (1 + (A.flatMap atoms).length) = 10 at len; omega)

lemma collect_four : Fits 4 c4 := by
  have a : Fits 11 c11 := end_fits _ (by decide)
  have b : Fits 10 c10 := end_fits _ (by decide)
  have d : Fits 9 c9 := step_fits b a
  have e : Fits 8 c8 := step_fits d b
  have f : Fits 7 c7 := step_fits e d
  have g : Fits 6 c6 := step_fits f e
  have h : Fits 5 c5 := step_fits g f
  exact step_fits h g

lemma passed_eq (x M : ℕ) : passed x M = Stripe.valid x M := rfl

lemma zero_step (a p : ℕ) (b : Bool) :
    (bif Nat.beq (Nat.land a p) 0 then false else b) = (((a &&& p) != 0) && b) := by
  change (bif ((a &&& p) == 0) then false else b) = (!((a &&& p) == 0) && b)
  cases ((a &&& p) == 0) <;> rfl

set_option maxRecDepth 4096 in
lemma active_eq (x a : ℕ) : active x a = ((a != 0) && supports x a) := by
  suffices h : active x a = supports x a by
    rw [h]
    by_cases t : a = 0
    · subst a
      simp [supports]
    rw [bne_iff_ne.mpr t,Bool.true_and]
  simp only [active,zero_step,supports,Bool.and_assoc,Bool.and_true,
    Quick.masks 0 (by decide),
    Quick.masks 1 (by decide),
    Quick.masks 2 (by decide),
    Quick.masks 3 (by decide),
    Quick.masks 4 (by decide),
    Quick.masks 5 (by decide),
    Quick.masks 6 (by decide),
    Quick.masks 7 (by decide),
    Quick.masks 8 (by decide),
    Quick.masks 9 (by decide)]
  rfl

end Packed

theorem quickGood_eq {L : Block} {H : Family} (P A : List ℕ) {M : ℕ}
    (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (_ep : P.toFinset = par ∩ L) (np : P.length = 4) (len : (A.flatMap atoms).length = 6) :
    quickGood P A M = goodLoss (P ++ A.flatMap atoms) M := by
  have eq : Packed.raw P A = fields 0 (P ++ A.flatMap atoms) := by
    rw [Packed.raw,Packed.collect_four A (fun i h => (v i h).1) (by omega),
      Packed.fields_append,np]
    rfl
  unfold quickGood goodLoss
  simp only [Packed.active_eq,Packed.passed_eq,eq]

end TapeRigidity.JD04.Scan
end

end

/- RapidCharges -/
section

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe

/- Use the same unrolled positions for the equality masks. -/
namespace QuickCost

def once (s z : ℕ) (n : ℕ) :=
  let w := Quick.token n
  bif Nat.beq w 0 then 0 else Quick.line z s w

def step (s : ℕ) (u v : ℕ → List ℕ → ℕ) (z : ℕ) (A : List ℕ) : ℕ :=
  List.casesOn (motive := fun _ => ℕ) A 0 fun n t =>
    Nat.lor (once s z n) (bif Packed.single n then u z t else v z t)

def e11 (_ : ℕ) (_ : List ℕ) : ℕ := 0
def e10 (_ : ℕ) (_ : List ℕ) : ℕ := 0
def e9 := step 9 e10 e11
def e8 := step 8 e9 e10
def e7 := step 7 e8 e9
def e6 := step 6 e7 e8
def e5 := step 5 e6 e7
def e4 := step 4 e5 e6
end QuickCost

def rapidCharges (P A : List ℕ) := Nat.xor (Stripe.one 1024) (QuickCost.e4 (Quick.indices P) A)
namespace QuickCost

lemma once_eq (s z n : ℕ) : once s z n = Quick.line z s (Quick.token n) := by
  unfold once
  dsimp only
  by_cases h : Quick.token n = 0
  · rw [h]
    change 0 = Quick.parent z 0 ^^^ Quick.parent z 0
    exact (Nat.xor_self _).symm
  have t : Nat.beq (Quick.token n) 0 = false :=
    Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
  rw [t]
  rfl

def Matches (s : ℕ) (u : ℕ → List ℕ → ℕ) : Prop :=
  ∀ (z : ℕ) (A : List ℕ), (∀ n ∈ A, n < 392) → s + (A.flatMap atoms).length = 10 →
    u z A = Quick.stream z s A

lemma end_matches (s : ℕ) (hs : 10 ≤ s) : Matches s (fun _ _ => 0) := by
  rintro z (_ | ⟨n,A⟩) valid len
  · rfl
  have pos : 0 < (atoms n).length := by
    unfold atoms
    dsimp only
    split <;> simp
  rw [List.flatMap_cons,List.length_append] at len
  omega

lemma step_matches {s : ℕ} {u v : ℕ → List ℕ → ℕ}
    (hu : Matches (s+1) u) (hv : Matches (s+2) v) : Matches s (step s u v) := by
  rintro z (_ | ⟨n,A⟩) valid len
  · rfl
  have tail (i : ℕ) (h : i ∈ A) := valid i (List.mem_cons_of_mem n h)
  have hn := mem_range.mpr (valid n (List.mem_cons_self ..))
  have cost := (Packed.action_ok n hn).1
  have c := (Quick.checked n hn).2
  rw [List.flatMap_cons,List.length_append,cost] at len
  change once s z n ||| (bif Packed.single n then u z A else v z A) =
    Quick.line z s (Quick.token n) ||| Quick.stream z (s+Quick.cost (Quick.token n)) A
  rw [once_eq,c,cost]
  apply congrArg (fun w => Quick.line z s (Quick.token n) ||| w)
  cases h : Packed.single n
  · rw [h] at len
    exact hv z A tail (by change s + (2+(A.flatMap atoms).length) = 10 at len; omega)
  · rw [h] at len
    exact hu z A tail (by change s + (1+(A.flatMap atoms).length) = 10 at len; omega)

lemma four : Matches 4 e4 := by
  have a : Matches 11 e11 := end_matches _ (by decide)
  have b : Matches 10 e10 := end_matches _ (by decide)
  have d : Matches 9 e9 := step_matches b a
  have e : Matches 8 e8 := step_matches d b
  have f : Matches 7 e7 := step_matches e d
  have g : Matches 6 e6 := step_matches f e
  have h : Matches 5 e5 := step_matches g f
  exact step_matches h g

end QuickCost

lemma rapidCharges_eq {L : Block} {H : Family} (P A : List ℕ)
    (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n)) (len : (A.flatMap atoms).length = 6) :
    rapidCharges P A = quickCharges P A := by
  rw [rapidCharges,quickCharges,QuickCost.four _ A (fun n h => (v n h).1) (by omega)]

theorem rapidCharges_valid {f : ℕ → ℕ} {L : Block} {H : Family} {P A : List ℕ}
    (g : State f L H) (c : Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (len : (P ++ A.flatMap atoms).length = 10) (k : ℕ) :
    (rapidCharges P A).testBit (assignment f (P ++ A.flatMap atoms) k) = true := by
  have n := len
  rw [List.length_append,np] at n
  rw [rapidCharges_eq P A v (by omega)]
  exact quickCharges_valid g c ep np v len k

end TapeRigidity.JD04.Scan
end

end

/- Finish -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


def finish (P A : List ℕ) : Bool :=
  fastNat (rapidCharges P A) fun d =>
  !(quickGood P A d) || !(Stripe.exactLoss (P ++ A.flatMap atoms) d) || known P A

def blocked (M : ℕ → ℕ → ℕ) (k n : ℕ) :=
  allCodes ^^^ compressed (column k) k (first n) (fun h => M (first n) (40+h))

def narrow (core n : ℕ) :=
  if core.testBit n then allCodes else core ||| 2^383

def inspectPlan (M : ℕ → ℕ → ℕ) (k : ℕ) :=
  let P := column k
  fastNat (flexible P) fun free =>
  fastNat (seeds M k P true) fun core =>
  fastNat (seeds M k P false) fun rest =>
  walkQ (finish P) free P (blocked M k) 6 6 core [] &&
    walkQ (finish P) free P (narrow core) 6 6 rest []


end Scan

end TapeRigidity.JD04
end

end
