import Mathlib.Init

-- StopRatios
section
/- Collatz adjacent first-hitting differences, elementary reduction.
The ratio comparison follows the approach of Nikzad, Frinkle and
Bagherzadeh, On Bounds for Reciprocal Sums and Residues in Collatz Orbits,
and SatoriYoukai, collatz-step-differences-lean4, PROOF.md.
Here the slack proportional to a single starting unit is retained. -/

namespace FirstStops

def step (n : Nat) := if n % 2 = 0 then n / 2 else 3*n+1

def run (k n : Nat) := Nat.rec (motive := fun _ => Nat) n (fun _ y => step y) k

def hits (n h : Nat) := run h n = 1 ∧ ∀ j : Nat, j < h → run j n ≠ 1

def law (n a b : Nat) : Prop :=
  ((b = a+1) ↔ n=1) ∧ ((b = a+6) ↔ n=2) ∧
  ((b = a+16) ↔ n=8) ∧ ((b = a+3) ↔ (n=4 ∨ n=5))

instance (n a b : Nat) : Decidable (law n a b) := by
  unfold law
  infer_instance

def window (x a : Nat) : Prop :=
  ∃ u : Nat, x * 6^u ≤ 2^a ∧ 3*2^a < 4*(x-1)*6^u

theorem excluded {n a d j : Nat} (lo : 4*6^j ≤ 3*2^d)
    (hi : 4*2^d ≤ 3*6^(j+1))
    (x : window n a) (y : window (n+1) (a+d)) : False := by
  obtain ⟨u,x₁,x₂⟩ := x
  obtain ⟨v,y₁,y₂⟩ := y
  rw [Nat.pow_add] at y₁ y₂
  rw [Nat.add_sub_cancel] at y₂
  by_cases hr : v ≤ u+j
  · have h := Nat.mul_le_mul_left (4*n) (Nat.pow_le_pow_right (by decide : 6>0) hr)
    rw [Nat.pow_add] at h
    suffices 4*n*(6^u*6^j) ≤ 3*(2^a*2^d) from Nat.lt_irrefl _ (Nat.lt_of_lt_of_le y₂ (Nat.le_trans h this))
    calc
      _ = (n*6^u)*(4*6^j) := by ac_rfl
      _ ≤ 2^a*(3*2^d) := Nat.mul_le_mul x₁ lo
      _ = _ := by ac_rfl
  · have hh : u+(j+1) ≤ v := by omega
    have hy : (n-1)*6^(u+(j+1)) ≤ 2^a*2^d := by
      exact Nat.le_trans (Nat.mul_le_mul (by omega : n-1 ≤ n+1)
        (Nat.pow_le_pow_right (by decide : 6>0) hh)) y₁
    rw [Nat.pow_add] at hy
    have hlt : 3*2^a*6^(j+1) < 3*2^a*6^(j+1) := by
      calc
        _ < 4*(n-1)*6^u*6^(j+1) :=
          Nat.mul_lt_mul_of_pos_right x₂ (Nat.pow_pos (by decide))
        _ = 4*((n-1)*(6^u*6^(j+1))) := by ac_rfl
        _ ≤ 4*(2^a*2^d) := Nat.mul_le_mul_left _ hy
        _ = 2^a*(4*2^d) := by ac_rfl
        _ ≤ 2^a*(3*6^(j+1)) := Nat.mul_le_mul_left _ hi
        _ = _ := by ac_rfl
    exact (Nat.lt_irrefl _ hlt)

theorem large {n a b : Nat} (hn : 8 < n)
    (x : window n a) (y : window (n+1) b) : law n a b := by
  have avoid (d j : Nat) (lo : 4*6^j ≤ 3*2^d) (hi : 4*2^d ≤ 3*6^(j+1)) :
      b ≠ a+d := by
    rintro rfl
    exact excluded lo hi x y
  have h₁ := avoid 1 0 (by decide) (by decide)
  have h₂ := avoid 6 2 (by decide) (by decide)
  have h₃ := avoid 16 6 (by decide) (by decide)
  have h₄ := avoid 3 1 (by decide) (by decide)
  unfold law
  omega

theorem run_step (k n : Nat) : run k (step n) = run (k+1) n := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem after {x h : Nat} (p : hits x h) (hx : x ≠ 1) :
    ∃ t : Nat, h=t+1 ∧ hits (step x) t := by
  cases h with
  | zero => exact False.elim (hx (show x=1 from p.1))
  | succ t =>
    refine ⟨t,rfl,?_,?_⟩
    · exact (run_step t x).trans p.1
    · intro j hj
      rw [run_step]
      exact p.2 _ (by omega)

def clock : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, x => if x=1 then 0 else clock f (step x) + 1

theorem clock_eq {x h f : Nat} (p : hits x h) (q : clock f x < f) :
    h=clock f x := by
  induction f generalizing x h with
  | zero => omega
  | succ f ih =>
    by_cases e : x=1
    · subst x
      have hn : h = 0 := Nat.eq_zero_of_not_pos (fun hpos => p.2 0 hpos rfl)
      simp [hn,clock]
    · obtain ⟨t,et,pt⟩ := after p e
      simp only [clock, e, ↓reduceIte] at q ⊢
      rw [et,ih pt (by omega)]

def smallOK (x : Nat) : Bool :=
  decide (clock 32 x < 32 ∧ clock 32 (x+1) < 32 ∧ law x (clock 32 x) (clock 32 (x+1)))

theorem small_table : ∀ i : Fin 15, smallOK (i.val+1) = true := by decide

theorem small {n a b : Nat} (hp : 0<n) (hn : n≤15) (pa : hits n a) (pb : hits (n+1) b) :
    law n a b := by
  have ok := small_table ⟨n-1,by omega⟩
  change smallOK (n-1+1) = true at ok
  rw [Nat.sub_add_cancel hp] at ok
  unfold smallOK at ok
  obtain ⟨h,h',w⟩ := of_decide_eq_true ok
  rw [clock_eq pa h,clock_eq pb h']
  exact w

theorem assemble
    (bound : ∀ n a : Nat, 16 ≤ n → hits n a → window n a)
    (n a b : Nat) (hp : 0<n) (pa : hits n a) (pb : hits (n+1) b) :
    law n a b := by
  by_cases hn : n≤15
  · exact small hp hn pa pb
  · exact large (by omega) (bound n a (by omega) pa) (bound (n+1) b (by omega) pb)

end FirstStops
end

-- ShortTrace
section
/- Ordinary first hits versus shortcut first hits. -/

namespace FirstStops

def bit (x : Nat) := x % 2
def jump (x : Nat) := if x % 2 = 0 then x/2 else (3*x+1)/2

def path : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => path k (jump x)

def odds : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => bit x + odds k (jump x)

def finish (x h : Nat) :=
  path h x=1 ∧ ∀ j, j<h → path j x≠1

theorem jump_eq (x : Nat) : 2*jump x = 3^(bit x) * x + bit x := by
  unfold jump bit
  split
  · rename_i a
    rw [a,Nat.pow_zero, Nat.one_mul]
    omega
  · rename_i a
    have b : x % 2 = 1 := by omega
    rw [b,Nat.pow_one]
    omega

theorem path_add (a b x : Nat) : path (a+b) x = path b (path a x) := by
  induction a generalizing x with
  | zero => simp [path]
  | succ a ih => rw [Nat.succ_add,path,path,ih]

theorem odds_add (a b x : Nat) :
    odds (a+b) x = odds a x + odds b (path a x) := by
  induction a generalizing x with
  | zero => simp [odds,path]
  | succ a ih => rw [Nat.succ_add,odds,odds,path,ih, Nat.add_assoc]

theorem finish_next {x h : Nat} (a : x≠1) (b : finish (jump x) h) :
    finish x (h+1) := by
  refine ⟨b.1,fun j hj => ?_⟩
  cases j with
  | zero => exact a
  | succ j => exact b.2 j (by omega)

theorem to_short {x a : Nat} (p : hits x a) :
    ∃ h, finish x h ∧ a=h+odds h x := by
  induction a using Nat.strongRecOn generalizing x with
  | ind a ih =>
    by_cases one : x=1
    · have ha : a=0 := Nat.eq_zero_of_not_pos (fun e => p.2 _ e one)
      exact ⟨0,⟨one,fun _ h => by omega⟩,ha⟩
    obtain ⟨u,au,pu⟩ := after p one
    by_cases ev : x % 2 = 0
    · have ej : step x = jump x := by simp [step, jump,ev]
      rw [ej] at pu
      obtain ⟨h,hf,he⟩ := ih u (by omega) pu
      refine ⟨h+1,finish_next one hf,?_⟩
      rw [odds,bit,ev]
      omega
    · have eo : step x = 3*x+1 := by simp [step,ev]
      have ne : step x ≠ 1 := by rw [eo]; omega
      obtain ⟨v,uv,pv⟩ := after pu ne
      have ej : step (step x) = jump x := by
        rw [eo]
        have ea : (3*x+1) % 2 = 0 := by omega
        simp [step,jump,ev,ea]
      rw [ej] at pv
      obtain ⟨h,hf,he⟩ := ih v (by omega) pv
      refine ⟨h+1,finish_next one hf,?_⟩
      rw [odds,bit]
      omega

theorem path_lower (h x : Nat) : 3^(odds h x)*x ≤ 2^h*path h x := by
  induction h generalizing x with
  | zero => simp [odds,path]
  | succ h ih =>
    rw [odds,path,Nat.pow_add,Nat.pow_succ]
    calc
      _ = 3^(odds h (jump x)) * (3^(bit x) * x) := by ac_rfl
      _ ≤ 3^(odds h (jump x)) * (2*jump x) :=
        Nat.mul_le_mul_left _ (by rw [jump_eq]; omega)
      _ = 2 * (3^(odds h (jump x))*jump x) := by ac_rfl
      _ ≤ 2 * (2^h*path h (jump x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ac_rfl

def margin (x h : Nat) := 3*2^h < 4*(x-1)*3^(odds h x)

theorem of_margin {x a h : Nat} (hf : finish x h)
    (eh : a=h+odds h x) (p : margin x h) : window x a := by
  have lo := path_lower h x
  rw [hf.1,Nat.mul_one] at lo
  refine ⟨odds h x,?_⟩
  rw [eh,Nat.pow_add,show 6 = 3*2 by decide,Nat.mul_pow]
  constructor
  · rw [← Nat.mul_assoc,Nat.mul_comm x]
    exact Nat.mul_le_mul_right _ lo
  · rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos (by decide))

theorem reduction (bound : ∀ x h, 16≤x → finish x h → margin x h)
    (n a b : Nat) (hp : 0<n) (pa : hits n a) (pb : hits (n+1) b) :
    law n a b := by
  refine assemble ?_ n a b hp pa pb
  intro x c hx pc
  obtain ⟨h,hf,he⟩ := to_short pc
  exact of_margin hf he (bound x h hx hf)

end FirstStops
end

-- ShortSwitch
section
/- Compare any two shortcut histories at a common end using their
integer intercepts. All times below refer to first hits. -/

namespace FirstStops

theorem trivial_path {x : Nat} (hx : x=1 ∨ x=2) (j : Nat) :
    path j x=1 ∨ path j x=2 := by
  induction j generalizing x with
  | zero => exact hx
  | succ j ih =>
    rw [path]
    apply ih
    rcases hx with e|e <;> subst x <;> decide

theorem before_big {x j k : Nat} (hz : 2 < path k x) (hj : j ≤ k) :
    path j x ≠ 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  intro he
  rw [path_add,he] at hz
  have hc := trivial_path (x:=1) (Or.inl rfl) d
  omega

theorem finish_drop {x h k : Nat} (hx : finish x h) (hz : 2 < path k x) :
    ∃ t, h=k+t ∧ finish (path k x) t := by
  have ht : k<h := Nat.lt_of_not_ge (fun hu => before_big hz hu hx.1)
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ht)
  refine ⟨t,e,?_,?_⟩
  · rw [← path_add,← e]
    exact hx.1
  · intro j hj
    rw [← path_add]
    exact hx.2 _ (by omega)

theorem finish_prepend {y z d t : Nat} (hy : path d y=z)
    (hz : 2<z) (p : finish z t) : finish y (d+t) := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [path_add,hy]
    exact p.1
  · by_cases e : j≤d
    · exact before_big (by rw [hy];exact hz : 2<path d y) e
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d≤j)
      rw [path_add,hy]
      exact p.2 i (by omega)

theorem shorter {x h k y d : Nat} (hx : finish x h) (hz : 2 < path k x)
    (hy : path d y=path k x) (hs : d<k) :
    ∃ t, h=k+t ∧ finish y (d+t) ∧ d+t<h := by
  obtain ⟨t,e,hf⟩ := finish_drop hx hz
  exact ⟨t,e,finish_prepend hy hz hf,by omega⟩

def offset : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => 3^(odds k (jump x))*bit x + 2*offset k (jump x)

theorem affine (k x : Nat) : 2^k*path k x = 3^(odds k x)*x + offset k x := by
  induction k generalizing x with
  | zero => simp [path,odds,offset]
  | succ k ih =>
    rw [path,odds,offset, Nat.pow_succ,Nat.pow_add]
    calc
      _ = 2 * (2^k*path k (jump x)) := by ac_rfl
      _ = 3^(odds k (jump x)) * (2*jump x) + 2*offset k (jump x) := by
        rw [ih,Nat.mul_add]
        ac_rfl
      _ = _ := by rw [jump_eq,Nat.mul_add];ac_rfl

def divPart (c k x : Nat) := 3^(odds k x) * (3*x-c)
def incPart (c k x : Nat) := 3^(odds k x) * c + 3*offset k x
def lost (c k x d y : Nat) := incPart c k x - 2^(k-d)*incPart c d y

theorem parts {c x : Nat} (hc : c≤3*x) (k : Nat) :
    divPart c k x + incPart c k x = 2^k*(3*path k x) := by
  unfold divPart incPart
  rw [← Nat.add_assoc,← Nat.mul_add, Nat.sub_add_cancel hc]
  calc
    _ = 3 * (3^(odds k x)*x + offset k x) := by rw [Nat.mul_add];ac_rfl
    _ = _ := by rw [← affine];ac_rfl

theorem intercept_swap {c x y k d : Nat} (hx : c≤3*x) (hy : c≤3*y)
    (h : path d y=path k x) (hd : d≤k) :
    divPart c k x + incPart c k x =
    2^(k-d)*divPart c d y + 2^(k-d)*incPart c d y := by
  rw [parts hx,← Nat.mul_add,parts hy,h,← Nat.mul_assoc (2^(k-d)) (2^d),← Nat.pow_add,Nat.sub_add_cancel hd]

theorem local_cost {c x y k d : Nat} (hx : c≤3*x) (hy : c≤3*y)
    (h : path d y=path k x) (hd : d≤k) :
    2^(k-d)*divPart c d y ≤ divPart c k x + lost c k x d y := by
  have e := intercept_swap hx hy h hd
  unfold lost
  omega

theorem total_cost {c x y k d : Nat} (hx : c≤3*x) (hy : c≤3*y)
    (h : path d y=path k x) (hd : d≤k) (t : Nat) :
    2^(k-d)*divPart c (d+t) y ≤
      divPart c (k+t) x + 3^(odds t (path k x))*lost c k x d y := by
  have e (v a : Nat) : divPart c (a+t) v = 3^(odds t (path a v))*divPart c a v := by
    unfold divPart
    rw [odds_add,Nat.pow_add]
    ac_rfl
  rw [e,e,h,← Nat.mul_add]
  calc
    _ = 3^(odds t (path k x)) * (2^(k-d)*divPart c d y) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (local_cost hx hy h hd)

end FirstStops
end

-- FloorTable
section
namespace FirstStops

def tst : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | f+1,x,a,b =>
    cond (Nat.beq x 1) (Nat.ble a b)
      (cond (Nat.beq (Nat.mod x 2) 0)
      (tst f (Nat.div x 2) (Nat.add a a) b)
      (tst f (Nat.div (Nat.add (Nat.mul 3 x) 1) 2) (Nat.add a a) (Nat.mul 3 b)))

def tabA : Nat := 0x19a1088b02d902d902d900f300f300f300f300f30051005100f300f3001b0051088b00510051005102d9001b02d9001b02d90051005100510009000902d9001b02d902d90051005100f30051001b005100f300f30009000900f300f30051000902d902d9001b001b0051001b0051001b00f300090009000900f300f300510009088b00f300f300f300f3001b0051001b00f300f3001b001b001b001b001b001b00f300510051005100f30003088b000302d900f300f300f30051005100f30003088b00f300f300f302d9001b0051001b001b001b001b001b005100510051001b00f300f30009000900f3000902d900090051005100510051001b001b00f30003088b02d900f300f300f3005102d9005100510051001b001b005100510009001b02d900f300f300f300f3000900f30009088b001b001b001b001b001b00f3000900f300f3001b001b02d9001b0051001b005100510003000302d902d900f3000300f300f300510051001b005100f3005102d9001b001b001b00510051001b000302d902d9005100510051005100f3005102d902d900090009005100510051000902d9001b001b001b0051000902d9000900f3005100510051001b001b0051000902d9005100510051088b000900f30009005100510009000900f300f3001b000900510051001b001b0051001b00f3001b00f3001b001b001b0051005100510001
def tabB : Nat := 0x19a0088a02d802d802cf00f200ee00f200ec00ec0050005000e900e9001a00500803004c004c004c02a2001a029c001a0295004a004a004a000800080287001a027e027e0047004700d100470017004700ce00ce0008000800ca00ca004300080251025100160016004100160040001600be00070007000700bc00bc003e0008066800b600b600b600b30014003b001400af00af00140014001300130013001400a700380038003800a4000205b1000201df00a100a100a100350035009b0002055700980098009801bd0011003100110010001000110011002f002f002f0011008900890005000500860005018b0005002b002c002c002c000e000e007d00020445016c0079007900760028015e002800260026000d000d002500250004000d013f006b006b006b0067000400650004037a000b000b000b000b000b005e0004005b005b000a000a0107000a001d000a001c001c0001000100f200f200500001004c004c001a001a0008001a0047001a00ce000800080008001600160007000100b600b600140014001300140038001400a100a10002000200110011001100020089000500050005000e0002007900020026000d000d000d00040004000b0002005b000a000a000a00f20001001a000100080008000100010014001400020001000500050002000200040002000a000200080001000100010002000200010000
def lookup8 (z i : Nat) := Nat.mod (Nat.shiftRight z (Nat.mul 16 i)) 65536

def endBound : Nat := 0x12b52db169e96012b52db169e96012351ffcaa9c8012351ffcaa9c801184ca73cdd15012351ffcaa9c8012b52db169e96012351ffcaa9c8012b52db169e96012b52db169e96010db20a88f46a010db20a88f46a011486d5cd5f29011486d5cd5f29010db20a88f46a010db20a88f46a010a10c2bec5db011c1fa5f67889011c1fa5f67889011c1fa5f678890110ce0440c473010db20a88f46a01067bfcf1f154010db20a88f46a0110ce0440c473011c1fa5f67889011c1fa5f67889011c1fa5f6788900e38e38e38e3900e38e38e38e39010a10c2bec5db010db20a88f46a00f927b119a81300f927b119a8130102f38e097a790102f38e097a79010a10c2bec5db0102f38e097a7900efbab407f5b30102f38e097a7900f5cd2fd2ff4100f5cd2fd2ff4100e38e38e38e3900e38e38e38e3900fc8de8db15cf00fc8de8db15cf00fc8de8db15cf00e38e38e38e3900e951c465484b00e951c465484b00efbab407f5b300efbab407f5b300fc8de8db15cf00efbab407f5b300ca4587e6b75000efbab407f5b300e62dd396a5c100efbab407f5b300efbab407f5b300efbab407f5b300e62dd396a5c100e62dd396a5c100e62dd396a5c100e38e38e38e3900e07e2450f6f100da7d7fd7ff5600da7d7fd7ff5600da7d7fd7ff5600e07e2450f6f100ca4587e6b75000e07e2450f6f100ca4587e6b75000cf65205a075f00cf65205a075f00ca4587e6b75000ca4587e6b75000d517bc78da6700d517bc78da6700d517bc78da6700ca4587e6b75000c4dcfdb574ff00d517bc78da6700d517bc78da6700d517bc78da6700cc9a8330935600aaaaaaaaaaab00c78c920f146400aaaaaaaaaaab00baddc4d33e0e00c236aa871bdb00c236aa871bdb00c236aa871bdb00b3cc0705f84700b3cc0705f84700b859e3de3f7100aaaaaaaaaaab00b16081d483e800bd6a6ea4505b00bd6a6ea4505b00bd6a6ea4505b00aefd534bf63800b3cc0705f84700bd6a6ea4505b00b3cc0705f8470097b425ed097c0097b425ed097c00b3cc0705f84700b3cc0705f84700aca25eb0fc5100aca25eb0fc5100aca25eb0fc5100b3cc0705f84700a3de1fe1ff8100a3de1fe1ff810097b425ed097c0097b425ed097c00a85e9b3cb9350097b425ed097c009b8bd84385870097b425ed097c00a85e9b3cb935009fd1cd5aa3cd009fd1cd5aa3cd009fd1cd5aa3cd009fd1cd5aa3cd009fd1cd5aa3cd009973e2646e81008000000000000095a96d8b4f4b0091a8ffe554e40091a8ffe554e40091a8ffe554e40095a96d8b4f4b0086d905447a35008a436ae6af950086d905447a35008e0fd2fb3c45008e0fd2fb3c450086d905447a350086d905447a35008e0fd2fb3c45008e0fd2fb3c450071c71c71c71d0086d905447a35007c93d88cd40a008179c704bd3d008179c704bd3d008179c704bd3d007ae697e97fa10071c71c71c71d007e46f46d8ae80071c71c71c71d0074a8e232a4260077dd5a03fada0077dd5a03fada0077dd5a03fada0077dd5a03fada0077dd5a03fada007316e9cb52e10071c71c71c71d006d3ebfebffab006d3ebfebffab006522c3f35ba8006522c3f35ba80067b2902d03b0006522c3f35ba8006a8bde3c6d34006522c3f35ba8006a8bde3c6d34006a8bde3c6d34005555555555560055555555555600611b55438dee00611b55438dee0059e60382fc2400555555555556005eb53752282e005eb53752282e0059e60382fc240059e60382fc24004bda12f684be0059e60382fc240056512f587e290059e60382fc240051ef0ff0ffc1004bda12f684be004bda12f684be004bda12f684be004fe8e6ad51e7004fe8e6ad51e7004fe8e6ad51e7004000000000000048d47ff2aa720048d47ff2aa7200436c82a23d1b00436c82a23d1b004707e97d9e2300436c82a23d1b004707e97d9e2300436c82a23d1b0040bce3825e9f0040bce3825e9f0038e38e38e38f0038e38e38e38f003beead01fd6d003beead01fd6d003beead01fd6d0038e38e38e38f00369f5ff5ffd600329161f9add400329161f9add400329161f9add4003545ef1e369a002aaaaaaaaaab00308daaa1c6f7002aaaaaaaaaab002f5a9ba91417002cf301c17e12002cf301c17e12002cf301c17e120025ed097b425f0025ed097b425f0027f47356a8f40020000000000000246a3ff955390021b641511e8e0021b641511e8e0021b641511e8e00205e71c12f50001c71c71c71c8001df75680feb7001c71c71c71c8001948b0fcd6ea001948b0fcd6ea001555555555560015555555555600167980e0bf0900167980e0bf090012f684bda130001000000000000010db20a88f470010db20a88f47000e38e38e38e4000e38e38e38e4000ca4587e6b75000aaaaaaaaaab000b3cc0705f850008000000000000086d905447a400071c71c71c72000555555555560004000000000000038e38e38e39000200000000000001000000000000010000000000
def getEnd (x : Nat) := Nat.mod (Nat.shiftRight endBound (Nat.mul 56 x)) 72057594037927936

def btst : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | f+1,x,a,b =>
    cond (Nat.ble x 255) (Nat.ble (Nat.mul a (getEnd x)) (Nat.mul b 1099511627776))
      (let m := Nat.mod x 256
       let c := lookup8 tabA m
       let z := Nat.add (lookup8 tabB m) (Nat.mul c (Nat.div x 256))
       btst f z (Nat.mul 256 a) (Nat.mul c b))


def pairOK (i : Nat) : Prop :=
  lookup8 tabA i = 3^(odds 8 i) ∧ lookup8 tabB i = path 8 i

instance (i : Nat) : Decidable (pairOK i) := by unfold pairOK;infer_instance

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem lookup_check : ∀ i : Fin 256, pairOK i.val := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem end_check : ∀ i : Fin 255, tst 130 (i.val+1) 1099511627776 (getEnd (i.val+1)) = true := by
  decide

theorem lift_once (x q : Nat) :
    bit (x+2*q) = bit x ∧ jump (x+2*q) = jump x+3^(bit x)*q := by
  have hb : (x+2*q) % 2 = x % 2 := by omega
  refine ⟨hb, ?_⟩
  unfold jump bit
  rw [hb]
  split
  · rename_i h
    rw [h,Nat.pow_zero,Nat.one_mul]
    omega
  · rename_i h
    rw [show x % 2=1 by omega,Nat.pow_one]
    omega

theorem lift_path (n x q : Nat) :
    odds n (x+2^n*q) = odds n x ∧
    path n (x+2^n*q) = path n x+3^(odds n x)*q := by
  induction n generalizing x q with
  | zero => simp [odds,path]
  | succ n ih =>
    rw [show 2^(n+1)*q = 2*(2^n*q) by rw [Nat.pow_succ];ac_rfl]
    obtain ⟨a,b⟩ := lift_once x (2^n*q)
    rw [show 3^(bit x)*(2^n*q) = 2^n*(3^(bit x)*q) by ac_rfl] at b
    obtain ⟨d,e⟩ := ih (jump x) (3^(bit x)*q)
    rw [odds,a,b,d,odds,path,b,e,path,Nat.pow_add]
    exact ⟨rfl,by ac_rfl⟩

theorem block_eq (x : Nat) :
    lookup8 tabA (x % 256)=3^(odds 8 x) ∧
    lookup8 tabB (x % 256) + lookup8 tabA (x % 256)*(x/256) = path 8 x := by
  obtain ⟨a,b⟩ := lookup_check ⟨x % 256, by omega⟩
  obtain ⟨c,d⟩ := lift_path 8 (x % 256) (x / 256)
  rw [show 2^8=256 by decide,Nat.mod_add_div] at c d
  exact ⟨by rw [c];exact a,by rw [d]; rw [a,b]⟩

theorem finish_zero {x : Nat} (p : finish x 0) : x=1 := p.1

theorem finish_tail {x t : Nat} (p : finish x (t+1)) :
    x≠1 ∧ finish (jump x) t := by
  refine ⟨p.2 0 (by omega),p.1,fun k e => ?_⟩
  exact p.2 (k+1) (by omega)

theorem small_correct {f x a b h : Nat} (p : finish x h) (ok : tst f x a b=true) :
    2^h*a ≤ 3^(odds h x)*b := by
  induction f generalizing x a b h with
  | zero => simp [tst] at ok
  | succ f ih =>
    simp only [tst,Bool.cond_eq_ite,Nat.beq_eq] at ok
    cases h with
    | zero =>
      have hx := finish_zero p
      rw [ite_eq_left hx,Nat.ble_eq] at ok
      simpa [odds] using ok
    | succ t =>
      obtain ⟨hne,pt⟩ := finish_tail p
      rw [ite_eq_right hne] at ok
      rw [odds,Nat.pow_succ,Nat.pow_add,bit]
      by_cases e : x % 2 = 0
      · rw [ite_eq_left (show Nat.mod x 2=0 from e)] at ok
        change tst f (x/2) (a+a) b=true at ok
        rw [show x/2=jump x by simp [jump,e]] at ok
        rw [e,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.two_mul]
        exact ih pt ok
      · rw [ite_eq_right (show Nat.mod x 2≠0 from e)] at ok
        change tst f ((3*x+1)/2) (a+a) (3*b)=true at ok
        rw [show (3*x+1)/2=jump x by simp [jump,e]] at ok
        rw [show x % 2=1 by omega,Nat.pow_one,Nat.mul_assoc,Nat.two_mul]
        exact Nat.le_trans (ih pt ok) (by exact Nat.le_of_eq (by ac_rfl))

end FirstStops
end

-- FloorBound
section
namespace FirstStops

theorem path_pos_input {x h : Nat} (p : finish x h) : 0<x := by
  have e : ∀ j, path j 0=0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  by_cases he : x=0
  · have g := p.1
    rw [he,e] at g
    omega
  · omega

theorem end_bound {x h a b : Nat} (p : finish x h) (hx : x≤255)
    (e : a*getEnd x≤b*1099511627776) : 2^h*a≤3^(odds h x)*b := by
  have hp := path_pos_input p
  have q := end_check ⟨x-1,by omega⟩
  change tst 130 (x-1+1) 1099511627776 (getEnd (x-1+1)) = true at q
  rw [Nat.sub_add_cancel hp] at q
  have v := small_correct p q
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<1099511627776)
  calc
    _ = (2^h*1099511627776)*a := by ac_rfl
    _ ≤ 3^(odds h x)*getEnd x*a := Nat.mul_le_mul_right _ v
    _ = 3^(odds h x)*(a*getEnd x) := by ac_rfl
    _ ≤ 3^(odds h x)*(b*1099511627776) := Nat.mul_le_mul_left _ e
    _ = _ := by ac_rfl

theorem big_steps {x h : Nat} (p : finish x h) (hx : 255 < x) :
    ∃ t, h=8+t ∧ finish (path 8 x) t := by
  have h8 : 8 ≤ h := by
    have z := path_lower h x
    rw [p.1,Nat.mul_one] at z
    have v := Nat.mul_le_mul_right x (show 1≤3^(odds h x) from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at v
    have q := Nat.le_trans v z
    by_cases hu : h≤7
    · have w := Nat.le_trans q (Nat.pow_le_pow_right (by decide : 2>0) hu)
      omega
    · omega
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le h8
  refine ⟨t,eq,?_,?_⟩
  · rw [← path_add,←eq]
    exact p.1
  · intro j hj
    rw [← path_add]
    exact p.2 _ (by omega)

theorem fast_correct {f x a b h : Nat} (p : finish x h) (ok : btst f x a b=true) :
    2^h*a ≤ 3^(odds h x)*b := by
  induction f generalizing x h a b with
  | zero => simp [btst] at ok
  | succ f ih =>
    simp only [btst,Bool.cond_eq_ite,Nat.ble_eq] at ok
    split at ok
    · rename_i hx
      rw [Nat.ble_eq] at ok
      exact end_bound p hx ok
    · rename_i hx
      obtain ⟨t,eq,pt⟩ := big_steps p (by omega)
      change btst f (lookup8 tabB (x % 256) + lookup8 tabA (x % 256)*(x/256))
        (256*a) (lookup8 tabA (x % 256)*b)=true at ok
      obtain ⟨e,e'⟩ := block_eq x
      rw [e',e] at ok
      rw [eq,odds_add,Nat.pow_add,Nat.pow_add]
      calc
        _ = 2^t * (256*a) := by rw [show 2^8=256 by decide];ac_rfl
        _ ≤ 3^(odds t (path 8 x))*(3^(odds 8 x)*b) := ih pt ok
        _ = _ := by ac_rfl

def lowChunk : Nat → Nat → Bool
  | 0,_ => true
  | j+1,x => btst 42 x 500000 (Nat.mul 626573 x) && lowChunk j (Nat.add x 2)

theorem low_chunk {x y n : Nat} (hc : lowChunk n x=true)
    (hlo : x ≤ y) (hhi : y < x+2*n) (ho : y % 2=x % 2) :
    btst 42 y 500000 (626573*y) = true := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [lowChunk,Bool.and_eq_true,Nat.add_eq] at hc
    by_cases e : x=y
    · subst x;exact hc.1
    · exact ih hc.2 (by omega) (by omega) (by omega)

def lowBox (n x : Nat) : Prop :=
  ∀ y, x≤y → y<x+2*n → y % 2=x % 2 → btst 42 y 500000 (626573*y)=true

theorem pair_boxes {n x : Nat} (a : lowBox n x) (b : lowBox n (x+2*n)) :
    lowBox (n+n) x := by
  intro y l h e
  by_cases lt : y<x+2*n
  · exact a y l lt e
  · exact b y (by omega) (by omega) (by omega)

theorem low_base {n x : Nat} (v : lowChunk n x=true) : lowBox n x :=
  fun _ h w e => low_chunk v h w e

end FirstStops
end

-- FloorCert
section
/- Every block is checked by reduction. Inputs are the positive odd numbers. -/
namespace FirstStops

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx1_1024 : lowBox 1024 1 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx2049_1024 : lowBox 1024 2049 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx4097_1024 : lowBox 1024 4097 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx6145_1024 : lowBox 1024 6145 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx8193_1024 : lowBox 1024 8193 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx10241_1024 : lowBox 1024 10241 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx12289_1024 : lowBox 1024 12289 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx14337_1024 : lowBox 1024 14337 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx16385_1024 : lowBox 1024 16385 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx18433_1024 : lowBox 1024 18433 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx20481_1024 : lowBox 1024 20481 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx22529_1024 : lowBox 1024 22529 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx24577_1024 : lowBox 1024 24577 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx26625_1024 : lowBox 1024 26625 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx28673_1024 : lowBox 1024 28673 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx30721_1024 : lowBox 1024 30721 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx32769_1024 : lowBox 1024 32769 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx34817_1024 : lowBox 1024 34817 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx36865_1024 : lowBox 1024 36865 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx38913_1024 : lowBox 1024 38913 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx40961_1024 : lowBox 1024 40961 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx43009_1024 : lowBox 1024 43009 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx45057_1024 : lowBox 1024 45057 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx47105_1024 : lowBox 1024 47105 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx49153_1024 : lowBox 1024 49153 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx51201_1024 : lowBox 1024 51201 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx53249_1024 : lowBox 1024 53249 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx55297_1024 : lowBox 1024 55297 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx57345_1024 : lowBox 1024 57345 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx59393_1024 : lowBox 1024 59393 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx61441_1024 : lowBox 1024 61441 := low_base (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem bx63489_1024 : lowBox 1024 63489 := low_base (by decide)

theorem bx1_2048 : lowBox 2048 1 :=
  pair_boxes bx1_1024 bx2049_1024

theorem bx4097_2048 : lowBox 2048 4097 :=
  pair_boxes bx4097_1024 bx6145_1024

theorem bx8193_2048 : lowBox 2048 8193 :=
  pair_boxes bx8193_1024 bx10241_1024

theorem bx12289_2048 : lowBox 2048 12289 :=
  pair_boxes bx12289_1024 bx14337_1024

theorem bx16385_2048 : lowBox 2048 16385 :=
  pair_boxes bx16385_1024 bx18433_1024

theorem bx20481_2048 : lowBox 2048 20481 :=
  pair_boxes bx20481_1024 bx22529_1024

theorem bx24577_2048 : lowBox 2048 24577 :=
  pair_boxes bx24577_1024 bx26625_1024

theorem bx28673_2048 : lowBox 2048 28673 :=
  pair_boxes bx28673_1024 bx30721_1024

theorem bx32769_2048 : lowBox 2048 32769 :=
  pair_boxes bx32769_1024 bx34817_1024

theorem bx36865_2048 : lowBox 2048 36865 :=
  pair_boxes bx36865_1024 bx38913_1024

theorem bx40961_2048 : lowBox 2048 40961 :=
  pair_boxes bx40961_1024 bx43009_1024

theorem bx45057_2048 : lowBox 2048 45057 :=
  pair_boxes bx45057_1024 bx47105_1024

theorem bx49153_2048 : lowBox 2048 49153 :=
  pair_boxes bx49153_1024 bx51201_1024

theorem bx53249_2048 : lowBox 2048 53249 :=
  pair_boxes bx53249_1024 bx55297_1024

theorem bx57345_2048 : lowBox 2048 57345 :=
  pair_boxes bx57345_1024 bx59393_1024

theorem bx61441_2048 : lowBox 2048 61441 :=
  pair_boxes bx61441_1024 bx63489_1024

theorem bx1_4096 : lowBox 4096 1 :=
  pair_boxes bx1_2048 bx4097_2048

theorem bx8193_4096 : lowBox 4096 8193 :=
  pair_boxes bx8193_2048 bx12289_2048

theorem bx16385_4096 : lowBox 4096 16385 :=
  pair_boxes bx16385_2048 bx20481_2048

theorem bx24577_4096 : lowBox 4096 24577 :=
  pair_boxes bx24577_2048 bx28673_2048

theorem bx32769_4096 : lowBox 4096 32769 :=
  pair_boxes bx32769_2048 bx36865_2048

theorem bx40961_4096 : lowBox 4096 40961 :=
  pair_boxes bx40961_2048 bx45057_2048

theorem bx49153_4096 : lowBox 4096 49153 :=
  pair_boxes bx49153_2048 bx53249_2048

theorem bx57345_4096 : lowBox 4096 57345 :=
  pair_boxes bx57345_2048 bx61441_2048

theorem bx1_8192 : lowBox 8192 1 :=
  pair_boxes bx1_4096 bx8193_4096

theorem bx16385_8192 : lowBox 8192 16385 :=
  pair_boxes bx16385_4096 bx24577_4096

theorem bx32769_8192 : lowBox 8192 32769 :=
  pair_boxes bx32769_4096 bx40961_4096

theorem bx49153_8192 : lowBox 8192 49153 :=
  pair_boxes bx49153_4096 bx57345_4096

theorem bx1_16384 : lowBox 16384 1 :=
  pair_boxes bx1_8192 bx16385_8192

theorem bx32769_16384 : lowBox 16384 32769 :=
  pair_boxes bx32769_8192 bx49153_8192

theorem bx1_32768 : lowBox 32768 1 :=
  pair_boxes bx1_16384 bx32769_16384

end FirstStops
end

-- FloorFinal
section
namespace FirstStops

theorem base65536 {x h : Nat} (hx : x≤65536) (p : finish x h) :
    2^h*500000 ≤ 3^(odds h x)*(626573*x) := by
  induction h generalizing x with
  | zero =>
    have := finish_zero p
    subst x
    decide
  | succ h ih =>
    have hp := path_pos_input p
    by_cases he : x % 2=0
    · have hq : jump x = x/2 := by simp [jump,he]
      have e : x = 2*jump x := by omega
      have v := ih (x:=jump x) (by omega) (finish_tail p).2
      rw [Nat.pow_succ,odds,bit,he,Nat.zero_add]
      calc
        _ = 2*(2^h*500000) := by ac_rfl
        _ ≤ 2*(3^(odds h (jump x))*(626573*jump x)) := Nat.mul_le_mul_left _ v
        _ = 3^(odds h (jump x))*(626573*(2*jump x)) := by ac_rfl
        _ = _ := by rw [←e]
    · exact fast_correct p (bx1_32768 x (by omega) (by omega) (by omega))

theorem finish_unique {x a b : Nat} (p : finish x a) (q : finish x b) : a=b := by
  have h : ¬a<b := fun e => q.2 _ e p.1
  have h' : ¬b<a := fun e => p.2 _ e q.1
  omega

theorem margin16 {h : Nat} (p : finish 16 h) : margin 16 h := by
  have f : finish 16 4 := by
    refine ⟨by decide,?_⟩
    intro j hj
    have w : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases w with rfl|rfl|rfl|rfl <;> decide
  rw [finish_unique p f]
  unfold margin
  decide

theorem low_margin {x h : Nat} (lo : 16≤x) (hi : x≤65536) (p : finish x h) :
    margin x h := by
  by_cases e : x=16
  · subst x; exact margin16 p
  have hp : 3*(626573*x) < 500000*(4*(x-1)) := by omega
  have hb := base65536 hi p
  unfold margin
  apply Nat.lt_of_mul_lt_mul_left (a:=500000)
  calc
    _ = 3*(2^h*500000) := by ac_rfl
    _ ≤ 3*(3^(odds h x)*(626573*x)) := Nat.mul_le_mul_left _ hb
    _ = 3*(626573*x)*3^(odds h x) := by ac_rfl
    _ < 500000*(4*(x-1))*3^(odds h x) :=
      Nat.mul_lt_mul_of_pos_right hp (Nat.pow_pos (by decide))
    _ = _ := by ac_rfl

theorem only_above (bound : ∀ x h, 65536<x → finish x h → margin x h)
    (n a b : Nat) (hp : 0<n) (pa : hits n a) (pb : hits (n+1) b) :
    law n a b := by
  refine reduction ?_ n a b hp pa pb
  intro x h hx p
  by_cases hle : x≤65536
  · exact low_margin hx hle p
  · exact bound x h (by omega) p

theorem through65535 (n a b : Nat) (hp : 0<n) (hn : n<65536)
    (pa : hits n a) (pb : hits (n+1) b) : law n a b := by
  by_cases h : n≤15
  · exact small hp h pa pb
  obtain ⟨j,pj,qj⟩ := to_short pa
  obtain ⟨k,pk,qk⟩ := to_short pb
  exact large (by omega) (of_margin pj qj (low_margin (by omega) (by omega) pj))
    (of_margin pk qk (low_margin (by omega) (by omega) pk))

end FirstStops
end

-- LayerTransfer
section
/- Transfer a bound for the residue to a larger interval by common
endpoint witnesses, with an exact cost for the two interval edges. -/

namespace FirstStops

def plain (p q x h : Nat) :=
  q * 2^h ≤ p * (3^(odds h x)*x)

def shifted (c p q x h : Nat) :=
  3*q*2^h ≤ p*divPart c h x

theorem floor_plain {x h : Nat} (hx : x≤65536) (p : finish x h) :
    plain 626573 500000 x h := by
  unfold plain
  calc
    _ = 2^h*500000 := Nat.mul_comm _ _
    _ ≤ 3^(odds h x)*(626573*x) := base65536 hx p
    _ = _ := by ac_rfl

theorem shifted_plain {c p q x h : Nat} (e : shifted c p q x h) :
    plain p q x h := by
  unfold plain
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  calc
    _ = 3*q*2^h := by ac_rfl
    _ ≤ p*divPart c h x := e
    _ ≤ p*(3^(odds h x)*(3*x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by ac_rfl

theorem edge_factor {c p q x a h : Nat} (hx : a≤x) (e : plain p q x h) :
    shifted c (p*(3*a)) (q*(3*a-c)) x h := by
  have hi : (3*a-c)*x ≤ a*(3*x-c) := by
    have t := Nat.mul_le_mul_left c hx
    rw [Nat.sub_mul,Nat.mul_sub, Nat.mul_comm a c,show 3*a*x=a*(3*x) by ac_rfl]
    omega
  unfold shifted divPart
  calc
    _ = 3 * (q*2^h) * (3*a-c) := by ac_rfl
    _ ≤ 3 * (p*(3^(odds h x)*x)) * (3*a-c) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 e)
    _ = (3*p*3^(odds h x))*((3*a-c)*x) := by ac_rfl
    _ ≤ (3*p*3^(odds h x))*(a*(3*x-c)) := Nat.mul_le_mul_left _ hi
    _ = _ := by ac_rfl

theorem free_switch {c p q x y k d t : Nat}
    (hx : c≤3*x) (hy : c≤3*y) (he : path d y=path k x) (hd : d≤k)
    (cost : incPart c k x ≤ 2^(k-d)*incPart c d y)
    (hb : shifted c p q y (d+t)) : shifted c p q x (k+t) := by
  have v := total_cost hx hy he hd t
  have z : lost c k x d y = 0 := Nat.sub_eq_zero_of_le cost
  rw [z,Nat.mul_zero,Nat.add_zero] at v
  unfold shifted
  calc
    _ = 2^(k-d)*(3*q*2^(d+t)) := by
      rw [show k+t=k-d+(d+t) by omega,Nat.pow_add]
      ac_rfl
    _ ≤ 2^(k-d)*(p*divPart c (d+t) y) := Nat.mul_le_mul_left _ hb
    _ = p*(2^(k-d)*divPart c (d+t) y) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ v

def witness (a m c x : Nat) : Prop :=
  ∃ k d y : Nat, d<k ∧ a≤y ∧ y≤m ∧ 2<path k x ∧
    path d y=path k x ∧ incPart c k x ≤ 2^(k-d)*incPart c d y

theorem sweep {a b m c p q : Nat} (ha : c≤3*a)
    (base : ∀ x h, a≤x → x≤b → finish x h → plain p q x h)
    (covering : ∀ x, b<x → x≤m → witness a m c x)
    {x h : Nat} (hx : a≤x) (hu : x≤m) (f : finish x h) :
    shifted c (p*(3*a)) (q*(3*a-c)) x h := by
  induction h using Nat.strongRecOn generalizing x with
  | ind h ih =>
    by_cases low : x≤b
    · exact edge_factor hx (base x h hx low f)
    obtain ⟨k,d,y,hd,hyl,hyu,hz,he,cp⟩ := covering x (by omega) hu
    obtain ⟨t,eq,hf,lt⟩ := shorter f hz he hd
    have prev := ih _ lt hyl hyu hf
    rw [eq]
    exact free_switch (by omega) (by omega) he (by omega) cp prev

theorem lift_interval {a b m c p q : Nat} (ha : c≤3*a)
    (base : ∀ x h, a≤x → x≤b → finish x h → plain p q x h)
    (covering : ∀ x, b<x → x≤m → witness a m c x)
    {x h : Nat} (hx : a≤x) (hu : x≤m) (f : finish x h) :
    plain (p*(3*a)) (q*(3*a-c)) x h :=
  shifted_plain (sweep ha base covering hx hu f)

end FirstStops
end

-- GapInterval
section
namespace FirstStops

/- Successful comparison with the empty inverse word. -/

theorem inc_nonneg {x k c : Nat} (hc : 0<c)
    (h : incPart c k x ≤ c*2^k) : 3^(odds k x) ≤ 2^k := by
  apply Nat.le_of_mul_le_mul_right _ hc
  unfold incPart at h
  rw [Nat.mul_comm c] at h
  omega

theorem step_word {a m c x k F : Nat} (ha : 2<a) (hx : c≤3*x) (hp : 0<c)
    (hlo : F*a ≤ x) (hhi : x ≤ m) (hk : 0<k)
    (hi : incPart c k x ≤ c*2^k) (hl : 2^k ≤ F*3^(odds k x)) :
    witness a m c x := by
  have low : a ≤ path k x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (by decide : 0<2))
    calc
      _ ≤ F*3^(odds k x)*a := Nat.mul_le_mul_right _ hl
      _ = 3^(odds k x)*(F*a) := by ac_rfl
      _ ≤ 3^(odds k x)*x := Nat.mul_le_mul_left _ hlo
      _ ≤ _ := path_lower k x
  have high : path k x ≤ x := by
    have e := parts hx k
    have h := Nat.mul_le_mul_right (3*x-c) (inc_nonneg hp hi)
    have v : 2^k*(3*path k x) ≤ 2^k*(3*x) := by
      calc
        _ = divPart c k x + incPart c k x := e.symm
        _ ≤ 2^k*(3*x-c) + c*2^k := Nat.add_le_add h hi
        _ = _ := by rw [Nat.mul_comm c,← Nat.mul_add,Nat.sub_add_cancel hx]
    have := Nat.le_of_mul_le_mul_left v (Nat.pow_pos (by decide))
    omega
  refine ⟨k,0,path k x,hk,low,Nat.le_trans high hhi,by omega,rfl,?_⟩
  simpa [incPart,odds,offset,Nat.mul_comm] using hi

def blockPass (c F r s g : Nat) : Bool :=
  Nat.ble 2 r && Nat.ble g (Nat.mul c r) && Nat.ble r (Nat.mul F s)

def finishPass (c F : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | t+1,r,y,s,g =>
    blockPass c F r s g ||
    cond (Nat.beq (Nat.mod y 2) 0)
      (finishPass c F t (Nat.add r r) (Nat.div y 2) s g)
      (finishPass c F t (Nat.add r r) (Nat.div (Nat.add (Nat.mul 3 y) 1) 2)
        (Nat.mul 3 s) (Nat.mul 3 (Nat.add g r)))

def wordPass (b c F t : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,x,r,y,s,g => Nat.ble x b || finishPass c F t r y s g
  | j+1,x,r,y,s,g =>
    blockPass c F r s g ||
    (let next := fun (a z : Nat) =>
       cond (Nat.beq (Nat.mod z 2) 0)
         (wordPass b c F t j a (Nat.add r r) (Nat.div z 2) s g)
         (wordPass b c F t j a (Nat.add r r) (Nat.div (Nat.add (Nat.mul 3 z) 1) 2)
           (Nat.mul 3 s) (Nat.mul 3 (Nat.add g r)))
     next x y && next (Nat.add x r) (Nat.add y s))

end FirstStops
end

-- WordLogic
section
namespace FirstStops

def wordGood (c F x : Nat) : Prop :=
  ∃ k : Nat, 0<k ∧ incPart c k x ≤ c*2^k ∧ 2^k ≤ F*3^(odds k x)

theorem path_succ (k x : Nat) : path (k+1) x=jump (path k x) := by
  rw [path_add]
  rfl

theorem odds_succ (k x : Nat) : odds (k+1) x=odds k x+bit (path k x) := by
  rw [odds_add]
  simp [odds]

theorem offset_succ (k x : Nat) :
    offset (k+1) x = 3^(bit (path k x))*offset k x + 2^k*bit (path k x) := by
  have e := affine (k+1) x
  rw [path_succ,odds_succ,Nat.pow_succ,Nat.pow_add,Nat.mul_assoc (2^k) 2,
    jump_eq,Nat.mul_add] at e
  have g : 2^k*(3^(bit (path k x))*path k x) =
      3^(odds k x)*3^(bit (path k x))*x + 3^(bit (path k x))*offset k x := by
    rw [show 2^k*(3^(bit (path k x))*path k x) =
        3^(bit (path k x))*(2^k*path k x) by ac_rfl,affine,Nat.mul_add]
    ac_rfl
  rw [g] at e
  omega

theorem inc_succ (c k x : Nat) :
    incPart c (k+1) x =
      3^(bit (path k x))*(incPart c k x + 2^k*bit (path k x)) := by
  unfold incPart
  rw [offset_succ,odds_succ,Nat.pow_add,Nat.mul_add 3,Nat.mul_add (3^(bit (path k x))),
    Nat.mul_add (3^(bit (path k x)))]
  have h : bit (path k x)=0 ∨ bit (path k x)=1 := by unfold bit; omega
  rcases h with e|e
  · rw [e,Nat.pow_zero]
    simp
  · rw [e,Nat.pow_one]
    ac_rfl

structure Frame (c X k q r y s g : Nat) : Prop where
  base : 2^k=r
  endEq : path k X=y+s*q
  slope : 3^(odds k X)=s
  charge : incPart c k X=g

theorem Frame.close {c X k q r y s g F : Nat} (v : Frame c X k q r y s g)
    (h : blockPass c F r s g=true) : wordGood c F X := by
  simp only [blockPass,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq] at h
  refine ⟨k,?_,?_,?_⟩
  · by_cases e : k=0
    · have z := v.base
      rw [e,Nat.pow_zero] at z
      omega
    · omega
  · rw [v.charge,v.base]
    exact h.1.2
  · rw [v.base,v.slope]
    exact h.2

theorem Frame.changeQ {c X k q r y s g : Nat} (v : Frame c X k q r y s g)
    (u z : Nat) (e : y+s*q=z+s*u) : Frame c X k u r z s g :=
  ⟨v.base,v.endEq.trans e,v.slope,v.charge⟩

theorem Frame.next {c X k q r y s g : Nat} (v : Frame c X k (2*q) r y s g) :
    Frame c X (k+1) q (r+r) (jump y) (3^(bit y)*s) (3^(bit y)*(g+r*bit y)) := by
  have e : path k X=y+2*(s*q) := by rw [v.endEq];ac_rfl
  obtain ⟨u,t⟩ := lift_once y (s*q)
  constructor
  · rw [Nat.pow_succ,v.base,Nat.mul_two]
  · rw [path_succ,e,t];ac_rfl
  · rw [odds_succ,Nat.pow_add,v.slope,e,u,Nat.mul_comm]
  · rw [inc_succ,v.base,v.charge,e,u]

theorem Frame.even {c X k q r y s g : Nat} (v : Frame c X k (2*q) r y s g)
    (e : y % 2=0) : Frame c X (k+1) q (r+r) (y/2) s g := by
  simpa [jump,bit,e] using v.next

theorem Frame.odd {c X k q r y s g : Nat} (v : Frame c X k (2*q) r y s g)
    (e : y % 2≠0) :
    Frame c X (k+1) q (r+r) ((3*y+1)/2) (3*s) (3*(g+r)) := by
  simpa [jump,bit,e,show y % 2=1 by omega] using v.next

end FirstStops
end

-- HighReach
section
namespace FirstStops.High

def flow (a b j x : Nat) := 3^(odds j x)*a + b*(3*offset j x)

/-- The height a/b has to stay strictly above every shorter unit alternative.
The variable n records how many steps are already in the known part. -/
structure Reach (n L a b x : Nat) : Prop where
  unit : x % 3≠0
  pos : 0<b
  guard : ∀ j, j≤L → ∀ d, d≤16 → d<n+j → ∀ y, y % 3≠0 → path d y=path j x →
    (b*2^j)*incPart 6 d y < flow a b j x * 2^d

theorem offset_join (i j x : Nat) :
    offset (i+j) x = 3^(odds j (path i x))*offset i x + 2^i*offset j (path i x) := by
  induction i generalizing x with
  | zero => simp [offset,path]
  | succ i ih =>
    rw [Nat.succ_add,offset,ih,odds_add,Nat.pow_add,path,offset,Nat.pow_succ]
    simp only [Nat.mul_add]
    ac_rfl

theorem flow_join (a b i j x : Nat) :
    flow a b (i+j) x = flow (flow a b i x) (b*2^i) j (path i x) := by
  unfold flow
  rw [offset_join,odds_add,Nat.pow_add]
  simp only [Nat.mul_add]
  ac_rfl

theorem mod_step {x : Nat} (hx : x % 3≠0) : jump x % 3≠0 := by
  have h := jump_eq x
  have e : bit x=0 ∨ bit x=1 := by unfold bit;omega
  rcases e with e|e
  · rw [e,Nat.pow_zero] at h
    omega
  · rw [e,Nat.pow_one] at h
    omega

theorem mod_path {x : Nat} (hx : x % 3≠0) (k : Nat) : path k x % 3≠0 := by
  induction k generalizing x with
  | zero => exact hx
  | succ _ ih => exact ih (mod_step hx)

theorem Reach.take {n L a b x i k : Nat} (h : Reach n L a b x)
    (hi : i+k≤L) {m : Nat} (hm : m≤n+i) :
    Reach m k (flow a b i x) (b*2^i) (path i x) := by
  refine ⟨mod_path h.unit _,Nat.mul_pos h.pos (Nat.pow_pos (by decide)),?_⟩
  intro j hj d hd hd' y hu he
  have u := h.guard (i+j) (by omega) d hd (by omega) y hu (by rwa [path_add])
  rw [flow_join,Nat.pow_add 2,← Nat.mul_assoc] at u
  exact u

theorem Reach.enlarge {n L a b x c d : Nat} (h : Reach n L a b x)
    (hd : 0<d) (hc : a*d≤c*b) : Reach n L c d x := by
  refine ⟨h.unit,hd,?_⟩
  intro j hj e he hn y hu hy
  apply Nat.lt_of_mul_lt_mul_right (a:=b)
  have f : flow a b j x * d ≤ flow c d j x * b := by
    unfold flow
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc (3^_)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (by apply Nat.le_of_eq; ac_rfl)
  calc
    _ = (b*2^j*incPart 6 e y)*d := by ac_rfl
    _ < flow a b j x*2^e*d :=
      Nat.mul_lt_mul_of_pos_right (h.guard j hj e he hn y hu hy) hd
    _ = flow a b j x*d*2^e := by ac_rfl
    _ ≤ flow c d j x*b*2^e := Nat.mul_le_mul_right _ f
    _ = _ := by ac_rfl

theorem Reach.current {n L a b x : Nat} (h : Reach n L a b x) (hn : 0<n) : b*6<a := by
  have r := h.guard 0 (by omega) 0 (by decide) (by omega) x h.unit rfl
  simpa [flow,incPart,odds,offset] using r

theorem Reach.stricter {n L a b x : Nat} (h : Reach n L a b x) (hn : 1<n)
    (hr : x % 9=2 ∨ x % 9=8) : b*21 < a*2 := by
  let y := (2*x-1)/3
  have ey : y % 2=1 := by dsimp [y];omega
  have hu : y % 3≠0 := by dsimp [y];omega
  have ep : path 1 y=path 0 x := by
    change jump y=x
    unfold jump
    rw [ey]
    dsimp [y]
    omega
  have v := h.guard 0 (by omega) 1 (by decide) (by omega) y hu ep
  simpa [flow,incPart,odds,offset,bit,ey] using v

end FirstStops.High
end

-- Glide
section
namespace FirstStops

theorem jump_large (x : Nat) : x≤2*jump x := by
  unfold jump
  split <;> omega

theorem last_step {x j : Nat} (hj : 0<j) : ∃ i, i<j ∧ path i x≤2*path j x := by
  cases j with
  | zero => omega
  | succ i =>
    rw [path_add]
    change ∃ t, t<i+1 ∧ path t x ≤ 2*jump (path i x)
    exact ⟨i,by omega,jump_large _⟩

theorem slope_bound {x j : Nat} (hx : 0<x) (hy : path j x≤x) :
    3^(odds j x) ≤ 2^j :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (path_lower j x) (Nat.mul_le_mul_left _ hy)) hx

theorem record_cost {j x : Nat} (hp : 0<path j x)
    (h : ∀ i, i≤j → path j x≤path i x) : 3*offset j x ≤ j*2^j := by
  induction j generalizing x with
  | zero => simp [offset]
  | succ j ih =>
    have he : path (j+1) x≤x := h 0 (by omega)
    have v := slope_bound (by omega : 0<x) he
    rw [odds,Nat.pow_add] at v
    have he' : 3*(3^(odds j (jump x))*bit x)≤2^(j+1) := by
      unfold bit at *
      by_cases ev : x % 2 = 0
      · simp [ev]
      · have ho : x % 2=1 := by omega
        rw [ho,Nat.pow_one] at v
        rw [ho,Nat.mul_one]
        exact v
    have hf : ∀ i, i≤j → path j (jump x)≤path i (jump x) :=
      fun i e => h (i+1) (by omega)
    have w := ih (x:=jump x) hp hf
    rw [offset,Nat.mul_add]
    calc
      _ ≤ 2^(j+1) + 2*(3*offset j (jump x)) :=
        Nat.add_le_add he' (Nat.le_of_eq (by ac_rfl))
      _ ≤ 2^(j+1)+2*(j*2^j) := Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _
      _ = _ := by rw [Nat.succ_mul j (2^(j+1)),Nat.pow_succ];ac_rfl

theorem glide_cost {x k a j : Nat} (hx : 0<x)
    (hj : j≤k) (hp : 0<path j x) (low : (a+1)*path j x≤a*x)
    (h : ∀ i, i≤j → path j x≤path i x) :
    incPart ((a+1)*k) j x ≤ ((a+1)*k)*2^j := by
  have v : (a+1)*3^(odds j x) ≤ a*2^j := by
    apply Nat.le_of_mul_le_mul_right _ hx
    calc
      _ = (a+1)*(3^(odds j x)*x) := by ac_rfl
      _ ≤ (a+1)*(2^j*path j x) := Nat.mul_le_mul_left _ (path_lower j x)
      _ = 2^j*((a+1)*path j x) := by ac_rfl
      _ ≤ 2^j*(a*x) := Nat.mul_le_mul_left _ low
      _ = _ := by ac_rfl
  unfold incPart
  calc
    _ = (a+1)*3^(odds j x)*k + 3*offset j x := by ac_rfl
    _ ≤ a*2^j*k + k*2^j :=
      Nat.add_le_add (Nat.mul_le_mul_right _ v) (Nat.le_trans (record_cost hp h)
        (Nat.mul_le_mul_right _ hj))
    _ = _ := by rw [Nat.succ_mul,Nat.add_mul];ac_rfl

theorem first {p : Nat → Prop} {j : Nat} (h : p j) :
    ∃ i, i≤j ∧ p i ∧ ∀ e, e<i → ¬p e := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases ex : ∃ e, e<j ∧ p e
    · obtain ⟨e,he,pe⟩ := ex
      obtain ⟨i,hi,pi,v⟩ := ih e he pe
      exact ⟨i,by omega,pi,v⟩
    · exact ⟨j,Nat.le_refl _,h,fun e he pe => ex ⟨e,he,pe⟩⟩

theorem glide_witness {x a b m k j : Nat} (ha : 0<a) (hb : 2<b)
    (lo : 4*b ≤ x) (hi : x≤m) (hj : j≤k) (drop : (a+1)*path j x≤a*x) :
    witness b m ((a+1)*k) x := by
  have xp : 0<x := by omega
  obtain ⟨s,hs,good,minimal⟩ := first (p:=fun i => (a+1)*path i x≤a*x) drop
  have sp : 0<s := by
    by_cases e : s=0
    · rw [e,path,Nat.succ_mul] at good
      omega
    · omega
  have upp : path s x≤x := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<a+1)
    exact Nat.le_trans good (Nat.mul_le_mul_right _ (by omega))
  have prev (i : Nat) (h : i<s) : x < 2*path i x := by
    have notLow := minimal i h
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    calc
      _ < (a+1)*path i x := Nat.lt_of_not_ge notLow
      _ ≤ (a*2)*path i x := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  obtain ⟨i,hsi,ei⟩ := last_step (x:=x) sp
  have yy : b≤path s x := by have := prev i hsi;omega
  have h : ∀ i, i≤s → path s x≤path i x := by
    intro i he
    by_cases e : i=s
    · rw [e];omega
    · have hm := minimal i (by omega)
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<a+1)
      omega
  refine ⟨s,0,path s x,sp,yy,Nat.le_trans upp hi,by omega,rfl,?_⟩
  have v := glide_cost xp (Nat.le_trans hs hj) (by omega) good h
  simpa [incPart,odds,offset,Nat.mul_comm] using v

end FirstStops
end

-- ShortCoalesce
section
/- A finite word check eliminates an infinite class of starting pairs.
The first 2^k starts are kept separate because the ordinary clock stops at 1. -/

namespace FirstStops

theorem before_limit {x h : Nat} (p : finish x h) : x ≤ 2^h := by
  have z := path_lower h x
  rw [p.1,Nat.mul_one] at z
  have e : 1 ≤ 3^(odds h x) := Nat.pow_pos (by decide)
  have w := Nat.mul_le_mul_right x e
  rw [Nat.one_mul] at w
  exact Nat.le_trans w z

theorem finish_cut {k x h : Nat} (p : finish x h) (hx : 2^k ≤ x) :
    ∃ t, h=k+t ∧ finish (path k x) t := by
  have hk : k ≤ h := by
    by_cases e : k ≤ h
    · exact e
    have a := Nat.pow_le_pow_right (by decide : 2>0) (by omega : h+1 ≤ k)
    have b := before_limit p
    rw [Nat.pow_succ] at a
    have hp : 0 < 2^h := Nat.pow_pos (by decide)
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨t,ht,?_,?_⟩
  · rw [←path_add,←ht];exact p.1
  · intro j hj
    rw [←path_add]
    exact p.2 _ (by omega)

def together (k n : Nat) : Prop :=
  odds k n=odds k (n+1) ∧ path k n=path k (n+1)

instance (k n : Nat) : Decidable (together k n) := by
  unfold together
  infer_instance

theorem together_lift {k r : Nat} (p : together k r) (q : Nat) :
    together k (r+2^k*q) := by
  obtain ⟨u,e⟩ := lift_path k r q
  obtain ⟨v,f⟩ := lift_path k (r+1) q
  unfold together
  rw [Nat.add_right_comm r,u,v,e,f,p.1,p.2]
  exact ⟨rfl,rfl⟩

theorem together_time {k n a b : Nat} (hn : 2^k≤n) (pa : hits n a)
    (pb : hits (n+1) b) (ht : together k n) : a=b := by
  obtain ⟨u,hp,he⟩ := to_short pa
  obtain ⟨v,hq,hf⟩ := to_short pb
  obtain ⟨i,ei,pi⟩ := finish_cut hp hn
  obtain ⟨j,ej,pj⟩ := finish_cut hq (by omega : 2^k ≤ n+1)
  rw [ht.2] at pi
  have hij := finish_unique pi pj
  rw [he,hf,ei,ej,odds_add,odds_add,ht.1,ht.2,hij]

theorem together_residue {k n a b : Nat} (hn : 2^k≤n) (pa : hits n a)
    (pb : hits (n+1) b) (ht : together k (n % 2^k)) : a=b := by
  have v := together_lift ht (n / 2^k)
  rw [Nat.mod_add_div] at v
  exact together_time hn pa pb v

theorem residue_law {k n a b : Nat} (hn : 8<n) (hk : 2^k≤n) (pa : hits n a)
    (pb : hits (n+1) b) (ht : together k (n % 2^k)) : law n a b := by
  have h := together_residue hk pa pb ht
  unfold law
  omega

theorem together_mod64 (r : Nat) :
    together 6 (r % 64) ↔ (r % 8=4 ∨ r % 16=2 ∨ r % 32=5 ∨ r % 32=22 ∨ r % 64=14 ∨ r % 64=45) := by
  have all : ∀ i : Fin 64, together 6 i.val ↔
      (i.val % 8=4 ∨ i.val % 16=2 ∨ i.val % 32=5 ∨ i.val % 32=22 ∨ i.val % 64=14 ∨ i.val % 64=45) :=
    by decide
  have e := all ⟨r % 64,by omega⟩
  change together 6 (r % 64) ↔
    (r % 64 % 8=4 ∨ r % 64 % 16=2 ∨ r % 64 % 32=5 ∨ r % 64 % 32=22 ∨ r % 64 % 64=14 ∨ r % 64 % 64=45) at e
  rw [e]
  omega

end FirstStops
end

-- UnitGate
section
namespace FirstStops
namespace Gate

def exitTo (a c x : Nat) : Prop :=
  ∃ k d y : Nat, d<k ∧ a≤y ∧ y≤x ∧ y % 3≠0 ∧ 2<path k x ∧
    path d y=path k x ∧ incPart c k x ≤ 2^(k-d)*incPart c d y

theorem move_bound {a b m c p q : Nat} (ha : c≤3*a)
    (base : ∀ x h, a≤x → x<b → finish x h → plain p q x h)
    (covering : ∀ x, b≤x → x<m → x % 3≠0 → exitTo a c x)
    {x h : Nat} (hx : a≤x) (hu : x<m) (un : x % 3≠0) (f : finish x h) :
    shifted c (p*(3*a)) (q*(3*a-c)) x h := by
  induction h using Nat.strongRecOn generalizing x with
  | ind h ih =>
    by_cases low : x<b
    · exact edge_factor hx (base x h hx low f)
    obtain ⟨k,d,y,hd,hyl,hyu,hy,hz,he,cp⟩ := covering x (by omega) hu un
    obtain ⟨t,eq,hf,lt⟩ := shorter f hz he hd
    have prev := ih _ lt hyl (Nat.lt_of_le_of_lt hyu hu) hy hf
    rw [eq]
    exact free_switch (by omega) (by omega) he (by omega) cp prev

theorem jump_unit {x : Nat} (h : x % 3≠0) : jump x % 3≠0 := by
  have a := jump_eq x
  have e : bit x=0 ∨ bit x=1 := by unfold bit;omega
  rcases e with e|e <;> rw [e] at a <;> simp only [Nat.pow_zero,Nat.pow_one] at a <;> omega

theorem stay_unit {x : Nat} (h : x % 3≠0) (k : Nat) : path k x % 3≠0 := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (jump_unit h)

theorem glide_exit {x a b k j : Nat} (ha : 0<a) (hb : 2<b)
    (lo : 4*b ≤ x) (un : x % 3≠0) (hj : j≤k) (drop : (a+1)*path j x≤a*x) :
    exitTo b ((a+1)*k) x := by
  have xp : 0<x := by omega
  obtain ⟨s,hs,good,minimal⟩ := first (p:=fun i => (a+1)*path i x≤a*x) drop
  have sp : 0<s := by
    by_cases e : s=0
    · rw [e,path,Nat.succ_mul] at good
      omega
    · omega
  have upp : path s x≤x := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<a+1)
    exact Nat.le_trans good (Nat.mul_le_mul_right _ (by omega))
  have prev (i : Nat) (h : i<s) : x < 2*path i x := by
    have notLow := minimal i h
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    calc
      _ < (a+1)*path i x := Nat.lt_of_not_ge notLow
      _ ≤ (a*2)*path i x := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  obtain ⟨i,hsi,ei⟩ := last_step (x:=x) sp
  have yy : b≤path s x := by have := prev i hsi;omega
  have h : ∀ i, i≤s → path s x≤path i x := by
    intro i he
    by_cases e : i=s
    · rw [e];omega
    · have hm := minimal i (by omega)
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<a+1)
      omega
  refine ⟨s,0,path s x,sp,yy,upp,stay_unit un s,by omega,rfl,?_⟩
  have v := glide_cost xp (Nat.le_trans hs hj) (by omega) good h
  simpa [incPart,odds,offset,Nat.mul_comm] using v

end Gate
end FirstStops
end

-- UnitMirror
section
namespace FirstStops.Gate

def town (k r q : Nat) := r+2^k*(3*q)

def region (b m c k r : Nat) : Prop :=
  ∀ q, b≤town k r q → town k r q<m → town k r q % 3≠0 → exitTo (b/4) c (town k r q)

theorem pair {b m c k r : Nat}
    (e : region b m c (k+1) r) (o : region b m c (k+1) (r+3*2^k)) :
    region b m c k r := by
  intro q lo hi hu
  have hq : q=2*(q/2)+q % 2 := by omega
  by_cases h : q % 2=0
  · have t : town k r q=town (k+1) r (q/2) := by
      unfold town
      rw [h,Nat.add_zero] at hq
      conv => lhs; rw [hq]
      rw [Nat.pow_succ]
      ac_rfl
    rw [t] at lo hi hu ⊢
    exact e _ lo hi hu
  · have t : town k r q=town (k+1) (r+3*2^k) (q/2) := by
      unfold town
      rw [show q % 2=1 by omega] at hq
      conv => lhs; rw [hq]
      rw [Nat.pow_succ,Nat.mul_add 3,Nat.mul_one,Nat.mul_add (2^k)]
      ac_rfl
    rw [t] at lo hi hu ⊢
    exact o _ lo hi hu

theorem regions {b m c : Nat}
    (f : region b m c 0 1) (g : region b m c 0 2)
    (x : Nat) (lo : b≤x) (hi : x<m) (hx : x % 3≠0) : exitTo (b/4) c x := by
  have t : x=town 0 (x % 3) (x/3) := by simpa [town] using (Nat.mod_add_div x 3).symm
  have h : region b m c 0 (x % 3) := by
    rcases (show x % 3=1 ∨ x % 3=2 by omega) with h|h
    · rw [h];exact f
    · rw [h];exact g
  rw [t] at hi lo hx ⊢
  exact h _ lo hi hx

theorem inc_lift (c k r q : Nat) :
    incPart c k (r+2^k*q)=incPart c k r := by
  obtain ⟨e,g⟩ := lift_path k r q
  have h : offset k (r+2^k*q)=offset k r := by
    have v := affine k (r+2^k*q)
    rw [g,e,Nat.mul_add,affine,Nat.mul_add (3^(odds k r)) r,
      show 2^k*(3^(odds k r)*q)=3^(odds k r)*(2^k*q) by ac_rfl] at v
    omega
  unfold incPart
  rw [e,h]

def hit (c k r d s : Nat) : Bool :=
  let a := 3^(odds k r)
  let p := 3^(odds d s)
  let v := a/p
  Nat.blt d k && Nat.blt 0 (s % 3) && Nat.beq (path d s) (path k r) &&
  Nat.beq a (p*v) && Nat.ble s r && Nat.ble r (4*s) &&
  Nat.ble (2^d*v) (2^k) && Nat.ble (2^k) (4*(2^d*v)) &&
  Nat.ble (incPart c k r) (2^(k-d)*incPart c d s)

theorem hit_region {b m c k r d s : Nat} (gb : 3*2^k≤b)
    (test : hit c k r d s=true) : region b m c k r := by
  intro q lo _ _
  let v := 3^(odds k r)/3^(odds d s)
  simp only [hit,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd,hs⟩,hx⟩,ha⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,he⟩ := test
  have low : 2^k*(3*q)≤4*(2^d*(3*(v*q))) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ h₄) (Nat.le_of_eq ?_)
    unfold v
    ac_rfl
  have high : 2^d*(3*(v*q))≤2^k*(3*q) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ h₃)
    unfold v
    ac_rfl
  unfold town at lo ⊢
  have pos : 2<path k (r+2^k*(3*q)) := by
    have bound := path_lower k (r+2^k*(3*q))
    have one := Nat.mul_le_mul_right (r+2^k*(3*q))
      (show 1≤3^(odds k (r+2^k*(3*q))) from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at one
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    have := Nat.pow_pos (a:=2) (n:=k) (by decide)
    rw [Nat.mul_comm _ 2]
    omega
  refine ⟨k,d,s+2^d*(3*(v*q)),hd,by omega,by omega,?_,pos,?_,?_⟩
  · rw [← Nat.mul_assoc,Nat.mul_comm (2^d),Nat.mul_assoc]
    omega
  · rw [(lift_path d s _).2,(lift_path k r _).2,hx,ha]
    unfold v
    ac_rfl
  · rw [inc_lift,inc_lift]
    exact he

end FirstStops.Gate
end

-- HighEcho
section
namespace FirstStops.High

theorem flow_lift (a b j x q : Nat) : flow a b j (x+2^j*q)=flow a b j x := by
  have g := Gate.inc_lift 0 j x q
  simp only [incPart,Nat.mul_zero,Nat.zero_add] at g
  unfold flow
  rw [(lift_path j x q).1,g]

theorem more_bits {k j : Nat} (hj : j≤k) (m q : Nat) :
    2^k*(m*q)=2^j*(m*(2^(k-j)*q)) := by
  conv => lhs; rw [← Nat.add_sub_of_le hj,Nat.pow_add]
  ac_rfl

/-- A witness at a single residue is uniform on its entire progression.
A zero-step return needs no divisibility test. -/
def echo (n k m x j d s : Nat) : Bool :=
  Nat.ble j k && Nat.ble d 16 && Nat.blt d (n+j) &&
  Nat.beq (path d s) (path j x) &&
  (Nat.beq d 0 || (Nat.blt 0 (s % 3) && Nat.beq ((3^(odds j x)*m) % (3^(odds d s)*3)) 0))

theorem compare_at {n L a b x j m q d s : Nat}
    (h : Reach n L a b (x+2^j*(m*q))) (hj : j≤L) (hd : d≤16) (ht : d<n+j)
    (he : path d s=path j x)
    (hv : d=0 ∨ (0<s % 3 ∧ 3^(odds d s)*3 ∣ 3^(odds j x)*m)) :
    (b*2^j)*incPart 6 d s < flow a b j x*2^d := by
  rw [← flow_lift a b j x (m*q)]
  rcases hv with hz|⟨hu,p,hp⟩
  · subst d
    have z := h.guard j hj 0 hd ht _ (mod_path h.unit j) rfl
    simpa only [incPart,odds,offset] using z
  let y := s+2^d*(3*(p*q))
  have hy : y % 3≠0 := by
    unfold y
    rw [show 2^d*(3*(p*q))=3*(2^d*(p*q)) by ac_rfl]
    omega
  have ey : path d y=path j (x+2^j*(m*q)) := by
    unfold y
    rw [(lift_path d s _).2,(lift_path j x _).2,he,← Nat.mul_assoc _ m q,hp]
    ac_rfl
  rw [← Gate.inc_lift 6 d s (3*(p*q))]
  exact h.guard j hj d hd ht y hy ey

theorem apply_echo {n L k a b x j m q d s : Nat} (hk : k≤L)
    (h : Reach n L a b (x+2^k*(m*q))) (e : echo n k m x j d s=true) :
    (b*2^j)*incPart 6 d s < flow a b j x*2^d := by
  simp only [echo,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at e
  obtain ⟨⟨⟨⟨hj,hd⟩,ht⟩,he⟩,hv⟩ := e
  rw [more_bits hj] at h
  apply compare_at h (Nat.le_trans hj hk) hd ht he
  exact hv.imp_right (fun ⟨v,w⟩ => ⟨v,Nat.dvd_of_mod_eq_zero w⟩)

/-- The table entry W denotes a strict lower bound W/8. -/
def guard8 (k x j d s W : Nat) :=
  echo 16 k 1 x j d s && Nat.ble (flow W 8 j x * 2^d) (8*2^j*incPart 6 d s)

theorem from_guard8 {k x j d s W L a b q : Nat} (hk : k≤L)
    (h : Reach 16 L a b (x+2^k*q)) (c : guard8 k x j d s W=true) :
    W*b < a*8 := by
  simp only [guard8,Bool.and_eq_true,Nat.ble_eq] at c
  apply Nat.lt_of_not_le
  intro e
  have u := h.enlarge (c:=W) (d:=8) (by decide) e
  have v : Reach 16 L W 8 (x+2^k*(1*q)) := by rwa [Nat.one_mul]
  exact Nat.not_lt_of_le c.2 (apply_echo hk v c.1)

end FirstStops.High
end

-- PackNat
section
/- Packing independent shortcuts into a single natural number. -/

namespace FirstStops.Pack

def rows (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0 + 2^w * rows w n (fun i => f (i+1))

def fits (w n : Nat) (f : Nat → Nat) : Prop := ∀ i, i<n → f i<2^w

theorem tail_fits {w n : Nat} {f : Nat → Nat} (h : fits w (n+1) f) :
    fits w n (fun i => f (i+1)) := fun i e => h (i+1) (by omega)

theorem rows_congr {w n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i=g i) :
    rows w n f=rows w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [rows,rows,h 0 (by omega)]
    exact congrArg (fun a => g 0+2^w*a) (ih (fun i hi => h (i+1) (by omega)))

theorem rows_zero (w n : Nat) : rows w n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rows,ih,Nat.mul_zero,Nat.add_zero]

theorem rows_sum (w n : Nat) (f g : Nat → Nat) :
    rows w n f + rows w n g = rows w n (fun i => f i+g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [rows,rows,rows,← ih,Nat.mul_add]
    ac_rfl

theorem rows_mul (w n a : Nat) (f : Nat → Nat) :
    a * rows w n f = rows w n (fun i => a*f i) := by
  induction n generalizing f with
  | zero => exact Nat.mul_zero _
  | succ n ih =>
    rw [rows,rows,Nat.mul_add,← ih]
    ac_rfl

theorem land_head {a b w : Nat} (ha : a<2^w) (hb : b<2^w) (x y : Nat) :
    (a+2^w*x) &&& (b+2^w*y) = (a &&& b)+2^w*(x &&& y) := by
  have p : 0<2^w := Nat.pow_pos (by decide)
  have t := Nat.mod_add_div ((a+2^w*x) &&& (b+2^w*y)) (2^w)
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.zero_add,Nat.zero_add] at t
  exact t.symm

theorem rows_and {w n : Nat} {f g : Nat → Nat}
    (hf : fits w n f) (hg : fits w n g) :
    rows w n f &&& rows w n g = rows w n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,rows,rows,land_head (hf 0 (by omega)) (hg 0 (by omega)),
      ih (tail_fits hf) (tail_fits hg)]

theorem rows_empty {w n : Nat} {f : Nat → Nat} :
    rows w n f=0 ↔ ∀ i, i<n → f i=0 := by
  constructor
  · induction n generalizing f with
    | zero => intro h i hi;omega
    | succ n ih =>
      intro e i hi
      rw [rows,Nat.add_eq_zero_iff,Nat.mul_eq_zero] at e
      cases i with
      | zero => exact e.1
      | succ i =>
        exact ih (f:=fun j => f (j+1)) (e.2.resolve_left
          (Nat.ne_of_gt (Nat.pow_pos (by decide)))) i (by omega)
  · intro h
    exact (rows_congr (w:=w) (g:=fun _ => 0) h).trans (rows_zero w n)

end FirstStops.Pack
end

-- PackJump
section
namespace FirstStops.Pack

def hop (B U x : Nat) : Nat :=
  let m := x &&& U
  let z := x &&& ((B-1)*m)
  (x+2*z+m) >>> 1

theorem land_one (x : Nat) : x &&& 1 = bit x := by
  exact Nat.and_two_pow_sub_one_eq_mod x 1

theorem mask_fits {w n : Nat} (f : Nat → Nat) :
    fits w n (fun i => (2^w-1)*bit (f i)) := by
  intro i _
  dsimp only
  have hp : 0<2^w := Nat.pow_pos (by decide)
  have h : bit (f i)=0 ∨ bit (f i)=1 := by unfold bit;omega
  rcases h with h|h <;> rw [h]
  · rw [Nat.mul_zero];omega
  · rw [Nat.mul_one];omega

theorem hop_ident {w x : Nat} (hx : x<2^w) :
    x + 2*(x &&& ((2^w-1)*bit x)) + bit x = 2*jump x := by
  rw [jump_eq]
  have h : bit x=0 ∨ bit x=1 := by unfold bit;omega
  rcases h with h|h
  · simp [h]
  · rw [h,Nat.mul_one,Nat.and_two_pow_sub_one_of_lt_two_pow hx,Nat.pow_one]
    omega

theorem hop_correct {w n : Nat} {f : Nat → Nat} (hw : 0<w) (hf : fits w n f) :
    hop (2^w) (rows w n (fun _ => 1)) (rows w n f) = rows w n (fun i => jump (f i)) := by
  have hu : fits w n (fun _ => 1) := fun _ _ =>
    Nat.pow_le_pow_right (by decide : 2>0) (by omega : 1≤w)
  have e : rows w n f &&& rows w n (fun _ => 1) = rows w n (fun i => bit (f i)) := by
    rw [rows_and hf hu]
    exact rows_congr (fun i _ => land_one (f i))
  unfold hop
  rw [e]
  dsimp only
  rw [rows_mul, rows_and hf (mask_fits f),rows_mul,rows_sum,rows_sum,
    Nat.shiftRight_eq_div_pow]
  have g := rows_congr (w:=w) (f:=fun i => f i+2*(f i &&& ((2^w-1)*bit (f i)))+bit (f i))
    (g:=fun i => 2*jump (f i)) (fun i hi => hop_ident (hf i hi))
  rw [g,← rows_mul,Nat.pow_one,Nat.mul_div_cancel_left _ (by decide)]

def repeatUnit (w n : Nat) := ((1 <<< (w*n))-1)/((1 <<< w)-1)

theorem unit_formula (w n : Nat) :
    (2^w-1)*rows w n (fun _ => 1)+1 = 2^(w*n) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    have hp : 0<2^w := Nat.pow_pos (by decide)
    rw [rows,Nat.mul_add,Nat.mul_one,Nat.mul_succ,Nat.pow_add,← ih,Nat.add_mul,Nat.one_mul]
    have g := Nat.sub_add_cancel (show 1 ≤ 2^w from hp)
    conv => rhs;rhs;rw [←g]
    ac_rfl

theorem repeat_unit {w : Nat} (hw : 0<w) (n : Nat) :
    repeatUnit w n = rows w n (fun _ => 1) := by
  have he : 1<2^w := Nat.pow_le_pow_right (by decide : 2>0) (by omega : 1≤w)
  have h : ∀ a, 1 <<< a = (2:Nat)^a := by
    intro a
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  unfold repeatUnit
  rw [h,h,← unit_formula,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

end FirstStops.Pack
end

-- PackRun
section
namespace FirstStops.Pack

theorem fits_up {w n : Nat} {f : Nat → Nat} (h : fits w n f) : fits (w+1) n f := by
  intro i hi
  have e := h i hi
  rw [Nat.pow_succ]
  omega

theorem fits_next {w n : Nat} {f : Nat → Nat} (h : fits w n f) :
    fits (w+1) n (fun i => jump (f i)) := by
  intro i hi
  have e := h i hi
  rw [Nat.pow_succ]
  dsimp only [jump]
  split <;> omega

theorem strip_high {w x : Nat} (hx : x<2^(w+1))
    (hm : x &&& (2^w) = 0) : x<2^w := by
  by_cases e : x<2^w
  · exact e
  · have a := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt e) hx
    have b := congrArg (fun y : Nat => y.testBit w) hm
    simp [Nat.testBit_and,a] at b

def topMask (w n : Nat) := (1 <<< w) * repeatUnit (w+1) n

theorem top_rows (w n : Nat) : topMask w n = rows (w+1) n (fun _ => 2^w) := by
  unfold topMask
  rw [repeat_unit (by omega),Nat.shiftLeft_eq,Nat.one_mul,rows_mul]
  simp

theorem guard_sufficient {w n : Nat} {f : Nat → Nat} (h : fits (w+1) n f)
    (test : rows (w+1) n f &&& topMask w n = 0) : fits w n f := by
  have lower : fits (w+1) n (fun _ => 2^w) := by
    intro i hi
    have hp : 0<2^w := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    dsimp only
    omega
  rw [top_rows,rows_and h lower,rows_empty] at test
  exact fun i hi => strip_high (h i hi) (test i hi)

/-- Compare all entries against the corresponding bounds. The input
to the test is the sum with the complement at the given width. -/
theorem check_limits {w n : Nat} {f g : Nat → Nat} (hf : fits w n f) (hg : fits w n g)
    (h : (rows (w+1) n f + rows (w+1) n (fun i => 2^w-1-g i)) &&& topMask w n = 0) :
    ∀ i, i<n → f i≤g i := by
  rw [rows_sum] at h
  have fit : fits (w+1) n (fun i => f i + (2^w-1-g i)) := by
    intro i hi
    have p := hf i hi
    rw [Nat.pow_succ]
    dsimp only
    omega
  intro i hi
  have v := guard_sufficient fit h i hi
  have hg' := hg i hi
  dsimp only at v
  omega

def scan (B U M A : Nat) : Nat → Nat → Bool
  | 0,z => Nat.beq (z &&& M) 0 && Nat.beq ((z+A) &&& M) 0
  | j+1,z => Nat.beq (z &&& M) 0 && scan B U M A j (hop B U z)

theorem scan_sound {w n k : Nat} {f g : Nat → Nat}
    (hf : fits (w+1) n f) (hg : fits w n g)
    (test : scan (2^(w+1)) (repeatUnit (w+1) n) (topMask w n)
      (rows (w+1) n (fun i => 2^w-1-g i)) k (rows (w+1) n f)=true) :
    ∀ i, i<n → path k (f i) ≤ g i := by
  induction k generalizing f with
  | zero =>
    rw [scan,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at test
    exact check_limits (guard_sufficient hf test.1) hg test.2
  | succ k ih =>
    rw [scan,Bool.and_eq_true,Nat.beq_eq] at test
    obtain ⟨a,b⟩ := test
    have ok := guard_sufficient hf a
    rw [repeat_unit (show 0<w+1 by omega),hop_correct (by omega) hf] at b
    rw [← repeat_unit (show 0<w+1 by omega)] at b
    exact ih (fits_next ok) b

end FirstStops.Pack
end

-- PackRamp
section
namespace FirstStops.Pack

def ones (w n : Nat) := rows w n (fun _ => 1)
def ramp (w n : Nat) := rows w n (fun i => i)

theorem ramp_rec (w n : Nat) :
    ramp w (n+1) = 2^w * (ramp w n + ones w n) := by
  unfold ones ramp
  rw [rows,Nat.zero_add,rows_sum]

theorem ones_rec (w n : Nat) : ones w (n+1) = 1+2^w*ones w n := by
  unfold ones
  rw [rows]

theorem ones_val (w n : Nat) : (2^w-1)*ones w n+1=2^(w*n) := unit_formula w n

theorem ramp_val (w n : Nat) :
    (2^w-1)*ramp w n + 2^w*ones w n = n*2^(w*n) := by
  induction n with
  | zero => simp [ramp,ones,rows]
  | succ n ih =>
    rw [ramp_rec,ones_rec,Nat.mul_succ w n,Nat.pow_add]
    calc
      _ = 2^w * (((2^w-1)*ramp w n + 2^w*ones w n) + ((2^w-1)*ones w n + 1)) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ = _ := by rw [ih,ones_val,Nat.succ_mul]; rw [Nat.mul_add];congr 1 <;> ac_rfl

def rampCode (w n : Nat) :=
  (n*(1 <<< (w*n)) - (1 <<< w)*repeatUnit w n) / ((1 <<< w)-1)

theorem single_shift (a : Nat) : (1:Nat) <<< a = 2^a := by
  rw [Nat.shiftLeft_eq,Nat.one_mul]

theorem ramp_eq {w : Nat} (hw : 0<w) (n : Nat) : rampCode w n = ramp w n := by
  have he : 1<2^w := Nat.pow_le_pow_right (by decide : 2>0) (by omega : 1≤w)
  unfold rampCode
  rw [single_shift,single_shift,repeat_unit hw,←ramp_val]
  change ((2^w-1)*ramp w n+2^w*ones w n-2^w*ones w n)/_ = _
  rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

def rampPack (w n a d : Nat) :=
  a*repeatUnit w n + d*rampCode w n

theorem encode {w : Nat} (hw : 0<w) (n a d : Nat) :
    rampPack w n a d = rows w n (fun i => a + d*i) := by
  unfold rampPack
  rw [repeat_unit hw,ramp_eq hw]
  unfold ramp
  rw [rows_mul,rows_mul,rows_sum,Nat.mul_one]

theorem sub_rows {w n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i<n → g i≤f i) :
    rows w n f - rows w n g = rows w n (fun i => f i - g i) := by
  have e : rows w n (fun i => f i-g i) + rows w n g = rows w n f := by
    rw [rows_sum]
    exact rows_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  exact Nat.sub_eq_of_eq_add e.symm

def linearScan (w n a d b e k : Nat) : Bool :=
  let U := repeatUnit (w+1) n
  let M := (1 <<< w)*U
  let A := ((1 <<< w)-1)*U - rampPack (w+1) n b e
  scan (1 <<< (w+1)) U M A k (rampPack (w+1) n a d)

theorem linearScan_ok {w n a d b e k : Nat}
    (ha : a+d*n<2^(w+1)) (hb : b+e*n<2^w)
    (test : linearScan w n a d b e k=true) :
    ∀ i, i<n → path k (a+d*i) ≤ b+e*i := by
  have hfg (x y m : Nat) (h : x+y*n<2^m) : fits m n (fun i => x+y*i) := by
    intro i hi
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left y (Nat.le_of_lt hi)) _) h
  have hg := hfg b e w hb
  unfold linearScan at test
  dsimp only at test
  rw [single_shift (w+1),encode (by omega),encode (by omega)] at test
  have hg' : ((1 <<< w)-1)*repeatUnit (w+1) n = rows (w+1) n (fun _ => 2^w-1) := by
    rw [single_shift,repeat_unit (by omega),rows_mul]
    simp
  rw [hg',sub_rows (by intro i hi;exact Nat.le_sub_one_of_lt (hg i hi))] at test
  exact scan_sound (hfg a d (w+1) ha) hg test

end FirstStops.Pack
end

-- PackField
section
namespace FirstStops.Pack

def cell (w v i : Nat) := v / 2^(w*i) % 2^w

theorem cell_fit (w v i : Nat) : cell w v i < 2^w :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem cell_lo (w i v : Nat) (h : v<2^(w*i)) : cell w v i=0 := by
  unfold cell
  rw [Nat.div_eq_of_lt h,Nat.zero_mod]

theorem cell_bound (w i n v : Nat) (h : v<2^(w*n)) (hi : cell w v i≠0) : i<n := by
  apply Nat.lt_of_not_le
  intro e
  exact hi (cell_lo w i v (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e))))

theorem row_limit {w n : Nat} {f : Nat → Nat} (h : fits w n f) :
    rows w n f<2^(w*n) := by
  induction n generalizing f with
  | zero => simp [rows]
  | succ n ih =>
    have hs := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt (ih (tail_fits h)))
    rw [Nat.mul_succ (2^w)] at hs
    rw [rows,Nat.mul_succ w,Nat.pow_add,Nat.mul_comm (2^(w*n))]
    have hh := h 0 (by omega)
    omega

theorem cell_succ (w v i : Nat) : cell w v (i+1)=cell w (v/2^w) i := by
  unfold cell
  rw [Nat.mul_succ w,Nat.add_comm (w*i),Nat.pow_add,Nat.div_div_eq_div_mul]

theorem cell_row {w n i : Nat} {f : Nat → Nat} (h : fits w n f) (hi : i<n) :
    cell w (rows w n f) i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    cases i with
    | zero =>
      simp only [cell,rows,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [cell_succ,rows,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt h0,Nat.zero_add]
      exact ih (tail_fits h) (by omega)

theorem decode {w n v : Nat} (h : v<2^(w*n)) : rows w n (cell w v)=v := by
  induction n generalizing v with
  | zero => simp at h;simpa [rows] using h.symm
  | succ n ih =>
    have hs : v/2^w<2^(w*n) := by
      rw [Nat.mul_succ w,Nat.pow_add] at h
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 h
    rw [rows,show (fun i => cell w v (i+1))=cell w (v/2^w) from funext (cell_succ w v),
      ih hs]
    simp only [cell,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mod_add_div]

theorem cell_and (w x y i : Nat) :
    cell w (x &&& y) i=cell w x i &&& cell w y i := by
  unfold cell
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem cell_or (w x y i : Nat) :
    cell w (x ||| y) i=cell w x i ||| cell w y i := by
  unfold cell
  rw [Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem cell_xor (w x y i : Nat) :
    cell w (x ^^^ y) i=cell w x i ^^^ cell w y i := by
  unfold cell
  rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem cell_shr (w v i d : Nat) :
    cell w (v >>> (w*d)) i=cell w v (i+d) := by
  unfold cell
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_add,Nat.add_comm (w*i),
    Nat.pow_add]

theorem cell_shl_low {w v i d : Nat} (hi : i<d) : cell w (v <<< (w*d)) i=0 := by
  unfold cell
  have a : 2^(w*i)*2^w ∣ (v <<< (w*d)) := by
    rw [Nat.shiftLeft_eq,← Nat.pow_add,← Nat.mul_succ]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi)))
      (Nat.dvd_mul_left _ _)
  rw [← Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd a,Nat.zero_div]

def paint (w n t : Nat) := ((1 <<< w)-1)*(t &&& repeatUnit w n)

theorem coat {w n i : Nat} (hw : 0<w) (t : Nat) (hi : i<n) :
    cell w (paint w n t) i=(2^w-1)*bit (cell w t i) := by
  have hu : fits w n (fun _ => 1) := fun _ _ =>
    Nat.pow_le_pow_right (by decide : 2>0) (by omega : 1≤w)
  let v := t &&& rows w n (fun _ => 1)
  have hd : rows w n (cell w v)=v := decode (Nat.lt_of_le_of_lt Nat.and_le_right (row_limit hu))
  have eq : rows w n (fun j => bit (cell w t j))=v := by
    refine (rows_congr ?_).trans hd
    intro j hj
    unfold v
    rw [cell_and,cell_row hu hj,land_one]
  unfold paint
  unfold v at eq
  rw [single_shift,repeat_unit hw,← eq,rows_mul]
  exact cell_row (mask_fits _) hi

theorem coat_all {w n i : Nat} (hw : 0<w) (t : Nat) (hi : i<n) :
    cell w (paint w n t) i=0 ∨ cell w (paint w n t) i=2^w-1 := by
  rw [coat hw t hi]
  have h : bit (cell w t i)=0 ∨ bit (cell w t i)=1 := by unfold bit;omega
  rcases h with q|q <;> simp [q]

end FirstStops.Pack
end

-- HighLeaf
section
namespace FirstStops.High
open Pack

def dex (w x i : Nat) := (x >>> (w*i)) &&& ((1 <<< w)-1)

theorem dex_eq (w x i : Nat) : dex w x i = cell w x i := by
  rw [dex,cell,Nat.shiftRight_eq_div_pow,single_shift,Nat.and_two_pow_sub_one_eq_mod]

def allAt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => allAt p i && p i

theorem allAt_ok {p : Nat → Bool} {n : Nat} (h : allAt p n=true) :
    ∀ i, i<n → p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allAt,Bool.and_eq_true] at h
    intro i hi
    by_cases e : i=n
    · rw [e]; exact h.2
    · exact ih h.1 i (by omega)

def highTest (k start pool cert i : Nat) : Bool :=
  let v := dex 16 pool i
  let a := dex 24 cert i
  Nat.ble v 32767 && guard8 k (start+i) (a % 16) (a/16 % 16) (a/256) (32767-v)

def highAll (k start pool cert count : Nat) := allAt (highTest k start pool cert) count

end FirstStops.High
end

-- HighCell
section
namespace FirstStops.High
open Pack

def Fit (w n x : Nat) := x < 2^(w*n)
def clip (w n x : Nat) := x &&& ((1 <<< (w*n))-1)
def paste (w n x y : Nat) := x ||| (y <<< (w*n))

theorem fit_zero (w n : Nat) : Fit w n 0 := Nat.pow_pos (by decide)

theorem Fit.bigger {w n m x : Nat} (h : Fit w n x) (e : n≤m) : Fit w m x :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e))

theorem Fit.empty {w n x i : Nat} (h : Fit w n x) (hi : n≤i) : cell w x i=0 :=
  cell_lo w i x (h.bigger hi)

theorem clip_eq (w n x : Nat) : clip w n x=x % 2^(w*n) := by
  rw [clip,single_shift,Nat.and_two_pow_sub_one_eq_mod]

theorem clip_fit (w n x : Nat) : Fit w n (clip w n x) := by
  rw [clip_eq]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem clipped {w n i : Nat} (x : Nat) (hi : i<n) : cell w (clip w n x) i=cell w x i := by
  rw [clip_eq,cell,cell,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  have hd : 2^(w*i)*2^w ∣ 2^(w*n) := by
    rw [← Nat.pow_add,← Nat.mul_succ]
    exact Nat.pow_dvd_pow _ (Nat.mul_le_mul_left w hi)
  rw [Nat.mod_mod_of_dvd _ hd]

theorem cell_hi (w x n j : Nat) : cell w (x <<< (w*n)) (n+j)=cell w x j := by
  rw [Nat.add_comm,← cell_shr,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem paste_in {i n : Nat} (w x y : Nat) (hi : i<n) :
    cell w (paste w n x y) i = cell w x i := by
  rw [paste,cell_or,cell_shl_low hi,Nat.or_zero]

theorem paste_out {w n x : Nat} (y j : Nat) (h : Fit w n x) :
    cell w (paste w n x y) (n+j) = cell w y j := by
  rw [paste,cell_or,h.empty (Nat.le_add_right _ _),cell_hi,Nat.zero_or]

theorem Fit.paste_fit {w n m x y : Nat} (h : Fit w n x) (k : Fit w m y) :
    Fit w (n+m) (paste w n x y) := by
  unfold paste Fit
  apply Nat.or_lt_two_pow
  · exact h.bigger (Nat.le_add_right _ _)
  · rw [Nat.shiftLeft_eq,Nat.mul_add,Nat.pow_add,Nat.mul_comm (2^_)]
    exact Nat.mul_lt_mul_of_pos_right k (Nat.pow_pos (by decide))

theorem cell_repeat {w n i : Nat} (hw : 0<w) (hi : i<n) (v : Nat) (hv : v<2^w) :
    cell w (v*repeatUnit w n) i=v := by
  rw [repeat_unit hw,rows_mul]
  simp only [Nat.mul_one]
  exact cell_row (f:=fun _ => v) (fun _ _ => hv) hi

theorem repeat_fit {w n v : Nat} (hw : 0<w) (hv : v<2^w) :
    Fit w n (v*repeatUnit w n) := by
  rw [repeat_unit hw,rows_mul]
  apply row_limit
  intro i hi
  rw [Nat.mul_one]
  exact hv

theorem cell_unit {w n i : Nat} (hw : 0<w) (hi : i<n) :
    cell w (repeatUnit w n) i=1 := by
  simpa only [Nat.one_mul] using cell_repeat hw hi 1
    (Nat.pow_le_pow_right (by decide : 2>0) (by omega : 1≤w))

end FirstStops.High
end

-- HighPacked
section
namespace FirstStops.High
open Pack

theorem pack_add {w n x y : Nat} (hx : Fit w n x) (hy : Fit w n y)
    (h : ∀ i, i<n → cell w x i+cell w y i<2^w) :
    Fit w n (x+y) ∧ ∀ i, i<n → cell w (x+y) i=cell w x i+cell w y i := by
  have he : rows w n (fun i => cell w x i+cell w y i)=x+y := by
    rw [← rows_sum,decode hx,decode hy]
  rw [← he]
  exact ⟨row_limit h,fun _ hi => cell_row h hi⟩

theorem pack_sub {w n x y : Nat} (hx : Fit w n x) (hy : Fit w n y)
    (h : ∀ i, i<n → cell w y i≤cell w x i) :
    Fit w n (x-y) ∧ ∀ i, i<n → cell w (x-y) i=cell w x i-cell w y i := by
  have he : rows w n (fun i => cell w x i-cell w y i)=x-y := by
    rw [← sub_rows h,decode hx,decode hy]
  have hfit : fits w n (fun i => cell w x i-cell w y i) :=
    fun i _ => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (cell_fit w x i)
  rw [← he]
  exact ⟨row_limit hfit,fun _ hi => cell_row hfit hi⟩

theorem low_add {w n x y : Nat} (h : ∀ i, i<n → cell w x i+cell w y i<2^w) :
    ∀ i, i<n → cell w (x+y) i=cell w x i+cell w y i := by
  have he : clip w n (x+y)=clip w n (clip w n x+clip w n y) := by
    simp only [clip_eq]
    exact Nat.add_mod _ _ _
  have hh := pack_add (clip_fit w n x) (clip_fit w n y)
    (fun i hi => by rw [clipped _ hi,clipped _ hi];exact h i hi)
  intro i hi
  rw [← clipped (x+y) hi,he,clipped _ hi,hh.2 _ hi,clipped _ hi,clipped _ hi]

theorem low_and {w x i k : Nat} (hk : k≤w) :
    cell w x i % 2^k=(x >>> (w*i)) % 2^k := by
  rw [cell,Nat.shiftRight_eq_div_pow,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hk)]

theorem cell_shift_mask {w i y d e : Nat} (h : d+e≤w) :
    cell w (y >>> d) i % 2^e = (cell w y i / 2^d) % 2^e := by
  rw [low_and (by omega : e≤w),Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,Nat.mul_comm (2^d),← Nat.div_div_eq_div_mul,cell,
    ← Nat.mod_mul_right_div_self]
  conv => rhs; rw [← Nat.mod_mul_right_div_self]
  rw [
    Nat.mod_mod_of_dvd _ (show 2^d*2^e∣2^w from
      by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow _ h)]

theorem top_bit {w v i : Nat} :
    cell (w+1) (v >>> w) i &&& 1=cell (w+1) v i/2^w := by
  have f : cell (w+1) v i/2^w<2 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
    rw [← Nat.pow_succ']
    exact cell_fit _ _ _
  rw [land_one,bit]
  exact (cell_shift_mask (e:=1) (d:=w) (Nat.le_refl _)).trans (Nat.mod_eq_of_lt f)

theorem top_zero {w v n : Nat} (test : v &&& topMask w n=0) :
    ∀ i, i<n → cell (w+1) v i<2^w := by
  have f : fits (w+1) n (fun _ => 2^w) :=
    fun i _ => Nat.pow_lt_pow_right (by decide) (by omega)
  intro i hi
  have h := congrArg (fun a => cell (w+1) a i) test
  rw [cell_and,top_rows,cell_row f hi] at h
  apply strip_high (cell_fit _ _ _)
  simpa only [cell,Nat.zero_div,Nat.zero_mod] using h

theorem sum_bit {w n i v : Nat} (hi : i<n) :
    cell (w+1) ((v >>> w) &&& repeatUnit (w+1) n) i=cell (w+1) v i/2^w := by
  rw [cell_and,cell_unit (by omega) hi,top_bit]

end FirstStops.High
end

-- HighTokens
section
namespace FirstStops.High
open Pack

def Strict8 (k r W : Nat) := ∀ L a b q, k≤L → Reach 16 L a b (r+2^k*q) → W*b<a*8

structure SoundHigh (start n pool : Nat) : Prop where
  fit : Fit 16 n pool
  bound : ∀ i, i<n → cell 16 pool i≤32767 ∧ Strict8 15 (start+i) (32767-cell 16 pool i)

theorem proved_high {start n pool : Nat} (cert : Nat)
    (h1 : Nat.blt pool (1 <<< (16*n))=true) (h2 : highAll 15 start pool cert n=true) :
    SoundHigh start n pool := by
  rw [single_shift,Nat.blt_eq] at h1
  refine ⟨h1,?_⟩
  intro i hi
  have h := allAt_ok h2 i hi
  simp only [highTest,dex_eq,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨h.1,fun _ _ _ _ hk p => from_guard8 hk p h.2⟩

theorem SoundHigh.join {a n m x y : Nat} (u : SoundHigh a n x) (v : SoundHigh (a+n) m y) :
    SoundHigh a (n+m) (paste 16 n x y) := by
  refine ⟨u.fit.paste_fit v.fit,?_⟩
  intro i hi
  by_cases h : i<n
  · rw [paste_in _ _ _ h]
    exact u.bound i h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
    rw [paste_out _ _ u.fit,← Nat.add_assoc]
    exact v.bound j (by omega)

def lowU (v : Nat) := v &&& 31
def lowS (v : Nat) := (v >>> 5) &&& 0x3fffff
def lowB (v : Nat) := (v >>> 27) &&& 0x3fffff
def lowG (v : Nat) := v >>> 49

def lowTest (start small cert i : Nat) : Bool :=
  let v := dex 64 small i
  let a := dex 24 cert i
  let x := start+i
  Nat.beq (lowU v) (odds 11 x) && Nat.ble (lowU v) 11 &&
  Nat.beq (lowS v) (3^(odds 11 x)) && Nat.beq (lowB v) (path 11 x) &&
  guard8 11 x (a % 16) (a/16 % 16) (a/256) (lowG v)

structure Word11 (r v : Nat) : Prop where
  count : lowU v=odds 11 r
  le : lowU v≤11
  slope : lowS v=3^(odds 11 r)
  endpoint : lowB v=path 11 r
  bound : Strict8 11 r (lowG v)

structure SoundLow (start n small : Nat) : Prop where
  fit : Fit 64 n small
  valid : ∀ i, i<n → Word11 (start+i) (dex 64 small i)

theorem proved_low {start n small : Nat} (cert : Nat)
    (h1 : Nat.blt small (1 <<< (64*n))=true) (h2 : allAt (lowTest start small cert) n=true) :
    SoundLow start n small := by
  rw [single_shift,Nat.blt_eq] at h1
  refine ⟨h1,?_⟩
  intro i hi
  have h := allAt_ok h2 i hi
  simp only [lowTest,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨a,b,c,d,fun _ _ _ _ hk p => from_guard8 hk p e⟩

theorem SoundLow.join {a n m x y : Nat} (u : SoundLow a n x) (v : SoundLow (a+n) m y) :
    SoundLow a (n+m) (paste 64 n x y) := by
  refine ⟨u.fit.paste_fit v.fit,?_⟩
  intro i hi
  by_cases h : i<n
  · rw [dex_eq,paste_in _ _ _ h,← dex_eq]
    exact u.valid i h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
    rw [dex_eq,paste_out _ _ u.fit,← dex_eq,← Nat.add_assoc]
    exact v.valid j (by omega)

end FirstStops.High
end

-- HighMark
section
namespace FirstStops.High
open Pack

/-- A height V/128, propagated through one word, rounded down after
subtracting one in order to respect the strict survival inequality. -/
def key (V r word : Nat) :=
  let p := lowB word * 384 * 2048 + lowS word * V - lowS word * (384*r)
  (p-1)/32768

def mark (small pool V x : Nat) : Nat :=
  let r := x % 2048
  let word := dex 64 small r
  let z := lowB word+lowS word*(x/2048)
  if V≤lowG word*16 then 0
  else if 32768≤cell 16 pool (z % 32768)+(key V r word+1) then 1 else 0

theorem mark_le (small pool V x : Nat) : mark small pool V x≤1 := by
  unfold mark
  dsimp only
  split
  · omega
  · split <;> omega

theorem periodic {x y : Nat} (small pool V : Nat) (h : x % 67108864=y % 67108864) :
    mark small pool V x=mark small pool V y := by
  have hl : x % 2048=y % 2048 := by omega
  have hg : x/2048 % 32768=y/2048 % 32768 := by omega
  have e (a b : Nat) : (a+b*(x/2048)) % 32768=(a+b*(y/2048)) % 32768 := by
    rw [Nat.add_mod,Nat.mul_mod,hg,← Nat.mul_mod,← Nat.add_mod]
  unfold mark
  dsimp only
  rw [hl,e]

theorem scaled_ident (a b r s o : Nat) (e : 2048*b=s*r+o) :
    b*384*2048+s*a-s*(384*r)=s*a+128*(3*o) := by
  rw [show b*384*2048=384*(2048*b) by ac_rfl,e,Nat.mul_add,
    show s*(384*r)=384*(s*r) by ac_rfl]
  omega

theorem key_eq {r word : Nat} (h : Word11 r word) (V : Nat) :
    key V r word=(flow V 128 11 r-1)/32768 := by
  have e := affine 11 r
  rw [show 2^11=2048 by decide] at e
  rw [key,h.endpoint,h.slope,flow,scaled_ident _ _ _ _ _ e]
theorem mark_reached {small pool V x L : Nat} (h1 : SoundLow 0 2048 small)
    (h2 : SoundHigh 0 32768 pool) (hl : 26≤L) (h : Reach 16 L V 128 x) :
    mark small pool V x=1 := by
  let r := x % 2048
  let q := x/2048
  let v := dex 64 small r
  have w : Word11 r v := by
    have u := h1.valid r (Nat.mod_lt _ (by decide))
    rwa [Nat.zero_add] at u
  have hr : Reach 16 L V 128 (r+2^11*q) := by
    dsimp only [r,q]
    rw [show 2^11=2048 by decide,Nat.mod_add_div]
    exact h
  have f := w.bound _ _ _ _ (by omega) hr
  have e : ¬V≤lowG v*16 := by omega
  have step := hr.take (i:=11) (k:=15) (by omega) (m:=16) (by omega)
  let z := lowB v+lowS v*q
  have ze : path 11 (r+2^11*q)=z := by
    unfold z
    rw [w.endpoint,w.slope,(lift_path _ _ _).2]
  rw [ze,flow_lift] at step
  have h3 := h2.bound (z % 32768) (Nat.mod_lt _ (by decide))
  rw [Nat.zero_add] at h3
  have g := h3.2 15 (flow V 128 11 r) (128*2^11) (z/32768) (by decide)
    (by rw [show 2^15=32768 by decide,Nat.mod_add_div];exact step)
  have l : 32768≤cell 16 pool (z % 32768)+(key V r v+1) := by
    rw [key_eq w]
    rw [show 128*2^11=262144 by decide] at g
    omega
  change (if V≤lowG v*16 then 0
    else if 32768≤cell 16 pool (z % 32768)+(key V r v+1) then 1 else 0)=1
  rw [ite_eq_right e,ite_eq_left l]

end FirstStops.High
end
