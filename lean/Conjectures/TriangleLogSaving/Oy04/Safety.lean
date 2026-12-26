import Conjectures.TriangleLogSaving.Oy04.Columns
import Conjectures.TriangleLogSaving.Oy04.Edge
import Conjectures.TriangleLogSaving.Oy04.Fixed

open Finset

/- Carry 32 orthogonality checks in parallel, with radix 2^40.
   Every signed dot product is bounded by 185 * 2^32 < 2^40. -/
def yhDot (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ouAcc (fun i => if (y4RM i).testBit x then -f i else f i) 185

private theorem yhAcc_sum (f : ℕ → ℤ) (n : ℕ) :
    ouAcc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ouAcc]
  | succ n ih => rw [ouAcc,ih,sum_range_succ]

theorem yhDot_sum (f : ℕ → ℤ) (x : ℕ) :
    yhDot f x = ∑ i ∈ range 185, if (y4RM i).testBit x then -f i else f i :=
  yhAcc_sum _ _

private theorem yhDot_pack (f : ℕ → ℕ → ℤ) (x m : ℕ) :
    yhDot (fun i => ouPack (fun k => f k i) m) x =
      ouPack (fun k => yhDot (f k) x) m := by
  induction m generalizing f with
  | zero => simp [yhDot_sum,ouPack]
  | succ m ih =>
    conv_rhs => rw [ouPack]
    change _ = yhDot (f 0) x + 1099511627776 * ouPack (fun k => yhDot ((fun t => f (t+1)) k) x) m
    rw [← ih (fun t => f (t+1)), yhDot_sum, yhDot_sum, yhDot_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ouPack]
    by_cases h : (y4RM i).testBit x = true
    · simp only [h, ite_true]
      ring
    · simp [h]

theorem yhUnpack_zero (f : ℕ → ℤ) (m : ℕ) (h : ouPack f m = 0)
    (hbound : ∀ k < m, -1099511627776 < f k ∧ f k < 1099511627776) :
    ∀ k < m, f k = 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [ouPack] at h
    have h0 := hbound 0 (Nat.succ_pos _)
    have h1 : f 0 = 0 := by omega
    intro k hk
    cases k with
    | zero => exact h1
    | succ k =>
      exact ih (fun j => f (j+1)) (by omega)
        (fun j hj => hbound (j+1) (Nat.succ_lt_succ hj)) k (Nat.lt_of_succ_lt_succ hk)

private theorem yhDot_small (f : ℕ → ℤ) (hf : ∀ i < 185, (f i).natAbs ≤ 4294967296)
    (x : ℕ) :
    -1099511627776 < yhDot f x ∧
      yhDot f x < 1099511627776 := by
  let g (i : ℕ) := if (y4RM i).testBit x then -f i else f i
  have hlo : ∑ _i ∈ range 185, (-4294967296:ℤ) ≤ ∑ i ∈ range 185, g i := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  have hhi : ∑ i ∈ range 185, g i ≤ ∑ _i ∈ range 185, (4294967296:ℤ) := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  rw [sum_const, card_range, nsmul_eq_mul] at hlo hhi
  change (-1099511627776:ℤ) < ouAcc g 185 ∧ ouAcc g 185 < _
  rw [yhAcc_sum]
  omega

theorem yhDot_real (f : ℕ → ℤ) (w : ℕ → ℝ) :
    ∑ i ∈ range 185, (f i : ℝ) * ouLin (y4Row i) w =
      ∑ x ∈ range 171, (yhDot f x : ℝ) * w x := by
  unfold ouLin
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [yhDot_sum, Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h : x ∈ y4Row i ↔ (y4RM i).testBit x = true := by
    simp only [y4Row,mem_filter,hx,true_and]
  rw [if_congr h rfl rfl]
  split
  · rw [Int.cast_neg,neg_mul,mul_neg]
  · rfl

private def yhOrthoCheck : Bool :=
  ((List.range 185).all fun i =>
    (yHDotPacked i == ouPack (fun t => yHRaw t i) 32) &&
    (List.range 32).all fun t => decide ((yHRaw t i).natAbs ≤ 4294967296)) &&
  ((List.range 171).all fun x => yhDot yHDotPacked x == 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem yhOrthoOK : yhOrthoCheck = true := by decide +kernel

private theorem yhZero (t x : ℕ) (ht : t < 32) (hx : x < 171) :
    yhDot (yHRaw t) x = 0 := by
  have h := yhOrthoOK
  simp only [yhOrthoCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  have h1 : yhDot (fun i => ouPack (fun k => yHRaw k i) 32) x = 0 := by
    rw [← h.2 x hx, yhDot_sum, yhDot_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(h.1 i (mem_range.mp hi)).1]
  rw [yhDot_pack yHRaw] at h1
  exact yhUnpack_zero _ _ h1
    (fun k hk => yhDot_small _ (fun i hi => (h.1 i hi).2 k hk) x) t ht

def yhV (d : ℕ → ℝ) (i : ℕ) : ℝ := if i < 181 then ouLin (ouRow i) d else 0

theorem yhOrtho (q : ℕ) (hq : q < 8) (d : ℕ → ℝ)
    (hfirst : yHFirst q = false → ouLin (y4Row (yHFst q)) d = 0)
    (hsecond : yHSecond q = false → ouLin (y4Row (yHFst q+1)) d = 0) :
    ∀ r < 4, ∑ i ∈ range 184, (yHK q r i : ℝ) * yhV d i = 0 := by
  intro r hr
  let t := 4*q+r
  have ht : t < 32 := by unfold t; omega
  have htq : t/4 = q := by unfold t; omega
  have htr : t % 4 = r := by unfold t; omega
  calc
    _ = ∑ i ∈ range 181, (yHK q r i : ℝ) * yhV d i := by
      symm
      refine sum_subset (range_mono (by decide : 181 ≤ 184)) ?_
      intro i _ h
      rw [yhV, if_neg (mt mem_range.mpr h), mul_zero]
    _ = ∑ i ∈ range 181, (yHRaw t i : ℝ) * ouLin (y4Row i) d := by
      refine sum_congr rfl fun i hi => ?_
      have hu := mem_range.mp hi
      rw [yhV,if_pos hu,yHRaw,if_pos hu,htq,htr,y4Row_old i hu]
    _ = ∑ i ∈ range 185, (yHRaw t i : ℝ) * ouLin (y4Row i) d := by
      refine sum_subset (range_mono (by decide : 181 ≤ 185)) ?_
      intro i _ hi
      rw [yHRaw, if_neg (mt mem_range.mpr hi), htq]
      split
      · rename_i h
        rw [h.1,hfirst h.2,mul_zero]
      · split
        · rename_i h
          rw [h.1,hsecond h.2,mul_zero]
        · rw [Int.cast_zero,zero_mul]
    _ = 0 := by
      rw [yhDot_real]
      refine sum_eq_zero fun x hx => ?_
      rw [yhZero t x ht (mem_range.mp hx), Int.cast_zero, zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 70000000 in
theorem yhGate0 : allTriples (yhGate 0) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 70000000 in
theorem yhGate4 : allTriples (yhGate 4) = true := by decide +kernel

/- When at least one of the two new rows balances the positive sum,
   only a small number of padded triples remain. Each table lookup
   checks its complete triple, so no uniqueness assumption about the
   indexing formula is required. -/
private def yhN (q : ℕ) : ℕ :=
  if q = 1 then 186 else
  if q = 2 then 99 else
  if q = 3 then 33 else
  if q = 5 then 120 else
  if q = 6 then 161 else
  if q = 7 then 33 else 0

private def yhModulus (q : ℕ) : ℕ :=
  if q = 1 then 1734 else
  if q = 2 then 825 else
  if q = 3 then 201 else
  if q = 5 then 1389 else
  if q = 6 then 1340 else
  if q = 7 then 201 else 0

private def yhCodes (q : ℕ) : ℕ :=
  if q = 1 then 0xb7b6b5b1b6b5abb6b5aab6b5a9b6b58db6b587b6b583b6b57fb6b57ab6b56fb6b561b6b544b6b533b6b50eb6b5b7b1b5b7abb5b1aab5b1a9b5b78db5b18db5a98db5b787b5b187b5b783b5b183b5ab83b5b77fb5b77ab5a97ab58d7ab5b76fb5ab6fb5b76eb56f6eb5b761b58361b57f44b5b733b58733b5b710b5ab10b5b70eb5b10eb57f0eb5b70bb5a90bb5b70ab5b709b5ab09b5b1b68db1a98db7b687b1b687b7b187b1aa87b1b683b7b67fb7b67aa98d7ab7b66fb7b66eab6f6eb7b661ab8361aa7f44aa8733b7b610b1b610abb6106eb610b7b110b76e10ab6e10b7b60eb1b60e7fb60eb1aa0eaa7f0eb7b60bb1b60ba9b60b7ab60b6eb60bb7b10bb1a90bb77a0ba97a0bb76e0bb7b60ab1b60a7fb60a7ab60a33b60ab7b10ab1aa0ab77f0aaa7f0ab77a0ab7330aaa330ab7b609b1b609abb6097fb6097ab60961b609b7b109b77f09b77a09b76109ab6109b7b608aab60887b60883b6080eb608b78708aa8708b78308b71008b70e08aa0e08b70b08b70a08aa0a08b70908b7b607abb6078db6076fb6070eb607b78d07b76f07ab6f07b71007ab1007b70e07b70b07b70a07b70907ab0907b7b60483b60444b6040eb604ab8304b70e04b70a04b70904ab0904b7b603aab6038db60387b60383b60344b6030eb603b78d03b78703aa8703b78303aa4403b71003b70e03aa0e03b70b03b70a03aa0a03b70903b7b602a9b6028db60287b60283b6020eb602b78d02a98d02b78702b78302b71002b70e02b70b02a90b02b70a02b70902 else
  if q = 2 then 0xb7b6b5b0b6b5abb6b5aab6b5a9b6b593b6b58db6b57ab6b574b6b569b6b54bb6b5b7b0b5b7aab5b7a9b5b793b5aa93b5b78db5a98db5b77ab5a97ab58d7ab5b774b5b074b5ab74b59369b5b74bb5744bb5b711b5ab11b5b70cb5aa0cb5b70bb5a90bb5b705b5b7b6b0b7b693b7aa93b7b68db7a98db7b67aa98d7ab7b674b0ab74aa9369b7b64bab744bb7b61174b611b77411ab7411b7b60c7ab60c69b60cb7aa0cb77a0caa690cb7b60ba9b60b7ab60b74b60bb7a90bb77a0ba97a0bb7740bb7b605b0b60593b605b7b005b79305aa9305b71105b70c05aa0c05b70b05b7b602a9b60293b6028db602b79302b78d02a98d02b71102b70c02b70b02a90b02b7b600b0b600abb6008db6004bb600b7b000b0ab00b78d00b74b00ab4b00b71100ab1100b70c00b70b00 else
  if q = 3 then 0xb7b6b5abb6b5aab6b5a9b6b58db6b57ab6b5b7abb5b7aab5b7a9b5b78db5a98db5b77ab5a97ab58d7ab5b70bb5a90bb5b7b68db7a98db7b67aa98d7ab7b60ba9b60b7ab60bb7a90bb77a0ba97a0bb7b602a9b6028db602b78d02a98d02b70b02a90b02 else
  if q = 5 then 0xb7b6b5abb6b5aab6b5a9b6b593b6b58db6b583b6b57ab6b56fb6b569b6b5b7abb5b7aab5b7a9b5b793b5aa93b5b78db5a98db5b783b5ab83b5b77ab5a97ab58d7ab5b76fb5ab6fb5b76eb56f6eb59369b5b761b58361b5b710b5ab10b5b70cb5aa0cb5b70bb5a90bb5b709b5ab09b5b7b693b7aa93b7b68db7a98db7b683b7b67aa98d7ab7b66fb7b66eab6f6eaa9369b7b661ab8361b7b610abb6106eb610b76e10ab6e10b7b60c7ab60c69b60cb7aa0cb77a0caa690cb7b60ba9b60b7ab60b6eb60bb7a90bb77a0ba97a0bb76e0bb7b609abb6097ab60961b609b77a09b76109ab6109b7b607abb6078db6076fb607b78d07b76f07ab6f07b71007ab1007b70c07b70b07b70907ab0907b7b60593b60561b605b79305aa9305b76105b71005b70c05aa0c05b70b05b7b60483b60469b604ab8304b70904ab0904b70504b7b602a9b60293b6028db60283b602b79302b78d02a98d02b78302b71002b70c02b70b02a90b02b70902 else
  if q = 6 then 0xb7b6b5b1b6b5b0b6b5abb6b5aab6b5a9b6b58db6b587b6b57fb6b57ab6b574b6b54bb6b544b6b533b6b50eb6b5b7b1b5b7b0b5b1b0b5b1aab5b1a9b5b78db5b18db5a98db5b787b5b187b5b77fb5b77ab5a97ab58d7ab5b774b5b074b5ab74b5b74bb5b14bb5744bb57f44b5b733b58733b5b711b5ab11b5b70eb5b10eb57f0eb5b70bb5a90bb5b70ab5b7b1b0b1b68db1a98db7b687b1b687b7b187b1aa87b7b67fb7b67aa98d7ab7b674b0ab74b7b64bb1b64bab744baa7f44aa8733b7b611b1b6117fb61174b611b7b111b77f11b77411ab7411b7b60eb1b60e7fb60eb1aa0eaa7f0eb7b60bb1b60ba9b60b7ab60b74b60bb7b10bb1a90bb77a0ba97a0bb7740bb7b60ab1b60a7fb60a7ab60a74b60a33b60ab7b10ab1aa0ab77f0aaa7f0ab77a0ab7740ab7330aaa330ab7b608b0b608aab60887b6080eb608b7b008b78708aa8708b71108b70e08aa0e08b70b08b70a08aa0a08b7b603b0b603aab6038db60387b60344b6030eb603b7b003b78d03b78703aa8703aa4403b71103b70e03aa0e03b70b03b70a03aa0a03b7b602a9b6028db60287b6020eb602b78d02a98d02b78702b71102b70e02b70b02a90b02b70a02b7b600b0b600abb6008db60087b6004bb600b7b000b0ab00b78d00b78700b74b00ab4b00b71100ab1100b70b00b70a00 else
  if q = 7 then 0xb7b6b5abb6b5aab6b5a9b6b58db6b57ab6b5b7abb5b7aab5b7a9b5b78db5a98db5b77ab5a97ab58d7ab5b70bb5a90bb5b7b68db7a98db7b67aa98d7ab7b60ba9b60b7ab60bb7a90bb77a0ba97a0bb7b602a9b6028db602b78d02a98d02b70b02a90b02 else 0

private def yhHash (q : ℕ) : ℕ :=
  if q = 1 then 0x36ffff281c0affffffffffffffffffffffffffffffffffffffffffffffffffffffffff46ffffff2a1e0bffffffffff48ffffffff21ffffffffffffffff56ffffffffffff4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02ffffb0ff38ffffff200dffff9affffffffff92ffffffffffffffffffff291d3d2effff251201ffffffffffffffffffffb1ffffffffffffff91ffffffffffffffffffffffffffff78ffffffffffffffffffffffffffffffffffffffffffffa1ffffffffffffffffffffffb7ffffffffffa8ff89ffffffffffffffffffff6bffff9658ffffffffffffffffffffffffffffffffffffffffffffffffffffffff82ffffffffffffff8effffffffff675d50ffffffffffffffffffffff34ffffffffffffffffffffffffffffffffffffffffffffffffffffffff6dffffff5e51ffffffffffffffff4132ffffff1605ffffffffffffffffffffffffffffffffffffffffffffa9ffffffffffffffff4298ffff741806ffffffff526c39ffff5affffff3b2dffff241000ffffffffffff4bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa2ffffffffff86ffffffffffffffffffffffffffffffffffffffffffffffff71ffffffff61ffffffffffffffffffffffffffffffffffaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff83ffffffffffb8ffff55ffffffffffffffffffffffffffffffffffffffffffffffffffff64ffffffffffffffffff87ffffffffff84ffffff81ffffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa5ffffffff3cffffffff11ffffffffffffffffffff72ffffffff655b4effffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffff9dffffffffffffffff75ff6effff695f53ffffffffffffffffff95ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffacffffffff4030ffff261504ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff63574cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9cffffffffffffffffffffffffffffffffffffffffffffffff5cffffb9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff99ffffffffffffffffffffffffff85ffffffffffffff80ffffffff7fffffffffffffff44ffff7d7c1a07ffff90ffffffffffffff7affffffffffffffa6ffffffffffffffffffff7bffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffff88ffffffffffffff62ffffffffffffffffffffffffffffffffffffffffffff76ff6fffff6a6054493affff2b220fffffffffffffff73ffffffff66ffffffffff79ffffffffffffff33ff9effffffffffffffffffb5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff31ffb3ffffffffffffffffffffffffff35ffffff1b09ffffffffffffffffffffffffffffffffffffff27ffffffffffffffffffffffffffffffff2cffa423ffffffffffffffff4affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7effffffffffffffffaf594dffffffffffffff68ffffffffffffffff0effffffffffffff3fffff9bff14ffffffffffffffffffffffffffff478cffffff1f0cffffffffffffffffffffffffffffffffffffffffff70ffffffff17ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff08ffffffffffffffffffffffffffffffffffffffffffffffffffffa0ffffffffffffffffffabffffff8dffffffffffffffffffffffffffffffffffffffffff37ffffffffffffffffffb2ffffffffffffffffffffffb6ffffff94ffffffffffffffffffffff93ffffffffffaeff773e2fffffff1303ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43ffff8bff19ffffffffffffffb4ffffffffffffffffffffffffffffffffffffffffffadffffffffff8affffffffffffffffffffffffffffffff45 else
  if q = 2 then 0xffffffffffffffffffffffff2bffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2c25ffffffffffffffffffffffffffffffffffffff51ffffffffffffffff355457ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2f28ffffffffffffffffffffffffffffffffff3affff41ffffff2d31ffffffffffffff13ff06ffffffffffff24ffffffffffffffffffffff1b20ff101601ffffffffffffffffffffffffffffffffffffffff4effff62ffffffff40ffffffffffffffffffffffffffffffffffffffffffff55ffffffffff3fffffffffff3dffffffffffffffffffff4361ff12ffffffff3bff1e1fff1439ff083cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5eff36ff59ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff42ffffffffffffffff3447ff49ff302affffffffff22ffff18ff0dffffffffffffffffffffffffffffffff26ffffffffffffffff60ffffffffff58ffffffffffffffffffffffffff1921ff0fff000cffffffffffffffffffffffffffffffffffffffffffffffffffffffff5affffffffffffffffffffff29ffff2effffffffff17ffffffffffffffffffffffffffffffffffffffffffffffffffffffff5cffffffffffffffffffffffffffffffffffffffffff0effffffffffff1cffff11ff03ff05ffffffffffffffffffffffffffff44ffffffffffffffff46ffffffffffffffffffffffffffffff0bffffffffff09ff4dffffffffffffffffffffffffffffffffffffffffffffffffffffffffff33ffff48ffff27ffffffffffffffffffffffffffffff4cffffffff53ffffffff38ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff15ff0affffffffffffffffffffffffffffffff50ffffffffffffffffffffffffffffffffffff37ffffff4affffffffff1affffffffffffffffffffffffff02ff04ffffffff32ffffffffff23ff5fffff5bffff07ffffffffffffffffffffffffffffffffffffffffff5256ffffffffff4bffffffffffffffffffff4fffffffffff455dffffffffffffff1dff3effffffffff else
  if q = 3 then 0xffffffffffffff0cffffffffffff0aff06ffffffff16ffffffffffffffff07ffffff04ffffff20ff1affffffff1bffffffffffffffffffff1cffffff0314ffffffffffffffffffffffffffffffff10ff0dff17ffffffffffffffff08ffffff19ff0effffffffffffffffffffffffffffffff00ffffffff09ffff15ffffffffffffffffffffffffff11ffffff13ffffffffffff0bffff18ffffffffff05ff1fffffffffffffffffff1effffffffffff01ffff1dffffffffffffffffffffff0fffffffffffff12ffff02 else
  if q = 5 then 0xffffffff20ffff10ff00ffffffffffffffffffffffffffff52ffffff6dff50ffffffffffffffffff4effffffffffffffff4dffffffffffffffffffff4b4affffffffffffffffff64ffff47ffffffffffffff55ffffffffff53ffffffffffffffffffffffffffffffffffffffff61ffffffffffffffffffffffffffffffffffffffffffffffffffffffff67ffffffffff70ffffffff6fffffffffff45ffffff403aff32ff2bff1e14ff0dffffffffffffffffffffff5bffffffffffffffffffffffffffffff4cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3c35ff2effffffff76ffffffffffffffffffffffff011fffff0fffffffffffffffffffffffff6effffffff266cffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f38ff300651ffffffff28ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5fff60ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff44ffffffffffff31ff2affffffffffffffffffffffffffffff49ffffffffffffffff3effffff58ff3dff12ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff75ffffffffffffffffffffffffffffffffffffffffffff5effffffffff42ffffffff33ffffffff6b25ffffff66ffffffffffffffffffffffffffffffffffffffffff43ffffffff37ffffffffffffff4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6affffffffffffffff22ff17ffff03ffffffffffffffffffffffffffff71ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff56ffff36ffffffffffffffffffffffffff05ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff74ffffffffffffffff6873ffffffffffffffffffffffffffffffffffffffffffffff41ffffff1bffff08ffffffffffffff65ffffffffffffffffffffffff5affffffffff13ff09ffffffffffffffffffff63ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff21ff15ffff0246ffffffffff72ffffffffffffffffffffffffffffffffffffffffff5cffffffffffffffff39ffffffffffffffff0cffff3b27ffff1dff070bffffffffffffffffffffffffffffffffffff57ffffffffffffffffffffff62ffffffffff11ffffffffffffffffff24ff18ffff04ffffffffffffffffff34ffffffffffffffffffffffffffffffffffffffffffffffff5d0effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff29ffffffff0aff59ffffffffffffffffffff2fff2dff1cff19ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff69ffffffffffffffffffff16ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff48ffffffffffffffffffffffffffffff54ffffffffffffffffffffffffffffffffffffffffffffffffffffffff23ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77ffffffffffffffffff else
  if q = 6 then 0xffffffffffffffffffff89ffffffffffffffffffffffff306dffffff1e10ff00ffffffffffffa0ffffffffffffff95ffffffffffffffffffffffffffffffffffffffff32ffffff0d20ff7cffffffffffffffffff6fffffffffffffff6bffffffff6affffffffff68ffffffffffffffff4effffffffffffffffffffffffffffffffffffffffffffffffffffffffff5dff66ffffff4f44ffffffffffffffffffffffffffffffff78ffffffffffffffffffffffffffffffff36ffffffff25159a06ffffffffffffffffffff61ffff59ffff544aff3cffffffff2e1cff0fffffffffffffff0affffffffffff90ffffffffffffffffffff3effffffffffffffffffffffffffffffff85ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff33ffffffff2113ffffffffffffffffffffffffffffffff7effffffffff2b1aff0cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff37ffff8bff27ffff09ffffffffffffffffffffffffffffffff4cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9effffff97ffffff94ffffff92ffffffffffffffffffffffffffffff74ffffffffffffffffffffffffffffffffffffffff63ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff79ffffffffffffffffffffffffffffff88ffffffffffff55ffffff41ffffffffffffffffffffffff80ffffff9fffffffffffffffffffffffffffffffffffffffffffffff86ffffffff04ffffffffffffffffffff71ffffffffff6effff3b5147ffff2dffff0effffff3829ffffff2818ffffffff81ffffffff67ffffffffff1187ffffffffffffffffffffffffffffffffffffff7aff65ffffffffffffffffffffffffffffffffff8affffff77ffffffffffffffff02ffffffffffffffffffffffffffff99ffffffffffffffffffffff60ffff58ffff5349ffffffff840564ffffffff69ffffffff7bffffffff084d408fffffffffffffff7dffffffffffffffffffffffffffffff83ffffffffffffffffffffffffffffff5affffffffffffffffffffff5cffffffffffff42ffffffffffffffffffffffffffffffffffffffffff34ffffffff2214ff03ffffffffffffffffffffffffffff75ffff16ffffffffffffffffffffffffffffffffffffffffff39ffffffff2a19ff0bffffffffffffffffffffffffffff9bffffffffff23ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5bffffffffff4b3f8effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6cffffffffffffffffffffffffffffffffff932fffffffff1dffffffffffffffffff9c31ffff96ff1f12ff01ffffffffffffffffffffffffffffffffffff98ffffffffffffffffffffffffffffffffff52ff8cffffffffffff1bffffffffffffffffffffffffffffffffffffffffffffffffffffffff73ffff56ffffff43ffffffffffffffffffff62ffffffffffffffffffffffffffffffffff7fffffff9dffffffffffffffffffffffffffffffffffffffff35ffffffff24ffffffff4576ffffffffffffffffffffff5effffffff3a50468dff2cffffffffffffffffffffffffff5fffff57ffffff48ffffffffffffff3dffffffff91ffffff7072ffff82ffffffffff2617ff07ffffffff else
  if q = 7 then 0xffffffffffffff0cffffffffffff0aff06ffffffff16ffffffffffffffff07ffffff04ffffff20ff1affffffff1bffffffffffffffffffff1cffffff0314ffffffffffffffffffffffffffffffff10ff0dff17ffffffffffffffff08ffffff19ff0effffffffffffffffffffffffffffffff00ffffffff09ffff15ffffffffffffffffffffffffff11ffffff13ffffffffffff0bffff18ffffffffff05ff1fffffffffffffffffff1effffffffffff01ffff1dffffffffffffffffffffff0fffffffffffff12ffff02 else 0

private def yhMask (q : ℕ) : ℕ :=
  if q = 1 then 0x20e00000020888400c002000000100008000000014f9c else
  if q = 2 then 0x10e000008200004100200000008000000000000021825 else
  if q = 3 then 0xe000000200004000000000000000000000000000804 else
  if q = 5 then 0xe00000820080400c202000000000000000000011ab4 else
  if q = 6 then 0x30e000000208084100000000008100008000000024d0d else
  if q = 7 then 0xe000000200004000000000000000000000000000804 else 0


private def yhAlt (q i slot : ℕ) : ℕ :=
  if (yhMask q).testBit i then i else 181+slot

private def yhLookup (q a b c : ℕ) : ℕ :=
  (yhHash q >>> (8*((a+256*b+65536*c) % yhModulus q))) % 256

private def yhLookupAt (q j k : ℕ) : ℕ :=
  (yhCodes q >>> (24*j+8*k)) % 256

private def yhMatch (q a b c : ℕ) : Bool :=
  let j := yhLookup q a b c
  decide (j < yhN q) && (yhLookupAt q j 0 == a) &&
    (yhLookupAt q j 1 == b) && (yhLookupAt q j 2 == c)

private def yhSparse (q a b c : ℕ) : Bool :=
  yhMatch q (yhAlt q a 0) (yhAlt q b 1) (yhAlt q c 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem yhMasks : ∀ q : Fin 8, q.val ≠ 0 → q.val ≠ 4 →
    ∀ i : Fin 184, (yhMask q.val).testBit i.val = yHKeep q.val i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 75000000 in
private theorem yhSparseAll : ∀ q : Fin 8, q.val ≠ 0 → q.val ≠ 4 →
    allTriples (yhSparse q.val) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem yhSparseMinors : ∀ q : Fin 8,
    ((List.range (yhN q.val)).all fun j =>
      yhFF q.val (yhLookupAt q.val j 0) (yhLookupAt q.val j 1)
        (yhLookupAt q.val j 2)) = true := by
  decide +kernel

theorem yhSparseCover (q : ℕ) (hq : q < 8) (h0 : q ≠ 0) (h4 : q ≠ 4) :
    ∃ f : ℕ → ℕ → ℕ → Bool, allTriples f = true ∧
    ∀ a b c, a < b → b < c → c < 184 → f a b c = true → yhGate q a b c = true := by
  refine ⟨yhSparse q, yhSparseAll ⟨q,hq⟩ h0 h4, ?_⟩
  intro a b c ha hb hc h
  have hp (i slot : ℕ) (hi : i < 184) : yhAlt q i slot = yHPad q i slot := by
    have he : (yhMask q).testBit i = yHKeep q i := yhMasks ⟨q,hq⟩ h0 h4 ⟨i,hi⟩
    rw [yhAlt, yHPad, he]
  unfold yhSparse at h
  rw [hp a 0 (by omega), hp b 1 (by omega), hp c 2 hc] at h
  simp only [yhMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hj,hA⟩,hB⟩,hC⟩ := h
  have hmin (j : ℕ) (hk : j < yhN q) :
      yhFF q (yhLookupAt q j 0) (yhLookupAt q j 1) (yhLookupAt q j 2) = true :=
    List.all_eq_true.mp (yhSparseMinors ⟨q,hq⟩) j (List.mem_range.mpr hk)
  have ht := hmin _ hj
  rw [hA,hB,hC] at ht
  exact ht

private theorem yhChoose (r : ℕ) (hr : r = 181 ∨ r = 183) (A B : Prop) :
    ∃ q : ℕ, q < 8 ∧ yHFst q = r ∧
      (yHFirst q = true ↔ A) ∧ (yHSecond q = true ↔ B) := by
  rcases hr with rfl|rfl <;> by_cases ha : A <;> by_cases hb : B
  · refine ⟨3, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨2, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨1, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨0, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨7, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨6, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨5, ?_⟩
    simp only [ha,hb]
    decide +kernel
  · refine ⟨4, ?_⟩
    simp only [ha,hb]
    decide +kernel

private theorem yhCover (q : ℕ) (hq : q < 8) :
    ∃ f : ℕ → ℕ → ℕ → Bool, allTriples f = true ∧
    ∀ a b c, a < b → b < c → c < 184 → f a b c = true → yhGate q a b c = true := by
  by_cases h0 : q = 0
  · subst q
    exact ⟨yhGate 0, yhGate0, fun _ _ _ _ _ _ h => h⟩
  by_cases h4 : q = 4
  · subst q
    exact ⟨yhGate 4, yhGate4, fun _ _ _ _ _ _ h => h⟩
  exact yhSparseCover q hq h0 h4

private theorem yhPadLt (q i j : ℕ) (hi : i < 184) (hj : j < 3) : yHPad q i j < 184 := by
  unfold yHPad
  split <;> omega

private theorem yhPadNe (q a b i j : ℕ) (hab : a ≠ b) (hij : i ≠ j) :
    yHPad q a i ≠ yHPad q b j := by
  have h (c : ℕ) (hc : yHKeep q c = true) : c < 181 := by
    simp only [yHKeep, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  unfold yHPad
  split
  · rename_i ha
    have ha' := h a ha
    split
    · exact hab
    · omega
  · split
    · rename_i hb
      have hb' := h b hb
      omega
    · omega

private theorem yhKeep_of (q : ℕ) (m : ℕ → ℝ) (hm : o4pos m)
    (hfirst : yHFirst q = true → ouLin (y4Row (yHFst q)) m = 0)
    (hsecond : yHSecond q = true → ouLin (y4Row (yHFst q+1)) m = 0)
    (i : ℕ) (hi : i < 181) (hz : ouLin (y4Row i) m = 0) : yHKeep q i = true := by
  have hf : 181 ≤ yHFst q ∧ yHFst q < 184 := by unfold yHFst; split <;> omega
  simp only [yHKeep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨hi,?_⟩,?_⟩
  · cases h : yHFirst q
    · exact Or.inl rfl
    · exact Or.inr (y4Cross_of m hm i _ (by omega) (by omega) (by omega) hz (hfirst h))
  · cases h : yHSecond q
    · exact Or.inl rfl
    · exact Or.inr (y4Cross_of m hm i _ (by omega) (by omega) (by omega) hz (hsecond h))

/- Once both rows of a retained pair are known, two flags suffice.
   A balanced new row restricts the old support by crossing. An unbalanced
   new row instead supplies a zero measurement of the difference. -/
set_option maxHeartbeats 2000000 in
private theorem yhRecover (w v : ℕ → ℝ) (hw : o4pos w) (hv : o4pos v)
    (e : ℕ) (he : e < 181) (hgood : y4Bad e = false)
    (hold : ∀ i < 181, i ≠ e → (ouLin (y4Row i) w)^2 = (ouLin (y4Row i) v)^2)
    (r : ℕ) (hr : r = 181 ∨ r = 183)
    (hL : (ouLin (y4Row r) w)^2 = (ouLin (y4Row r) v)^2)
    (hR : (ouLin (y4Row (r+1)) w)^2 = (ouLin (y4Row (r+1)) v)^2) :
    o4eq w v := by
  let m := fun x => w x + v x
  let d := fun x => w x - v x
  have hm : o4pos m := fun x hx => add_pos (hw x hx) (hv x hx)
  obtain ⟨q,hq,hrq,hfirst,hsecond⟩ := yhChoose r hr
    (ouLin (y4Row r) m = 0) (ouLin (y4Row (r+1)) m = 0)
  subst r
  have hfl : yHFirst q = false → ouLin (y4Row (yHFst q)) d = 0 := by
    intro hf
    apply ouDiff _ w v hL
    intro hz
    exact Bool.false_ne_true (hf.symm.trans (hfirst.mpr hz))
  have hfr : yHSecond q = false → ouLin (y4Row (yHFst q+1)) d = 0 := by
    intro hf
    apply ouDiff _ w v hR
    intro hz
    exact Bool.false_ne_true (hf.symm.trans (hsecond.mpr hz))
  obtain ⟨f,hf,hvalid⟩ := yhCover q hq
  obtain ⟨a,b,c,hab,hbc,hc,ht,hs⟩ := ouCover f hf m hm
  have htr := hvalid a b c hab hbc hc ht
  have hsup : ∀ i < 184, i ≠ yHPad q a 0 → i ≠ yHPad q b 1 →
      i ≠ yHPad q c 2 → i ≠ e → yhV d i = 0 := by
    intro i hi hia hib hic hie
    by_cases hi' : i < 181
    · rw [yhV, ite_eq_left hi', ← y4Row_old i hi']
      apply ouDiff _ w v (hold i hi' hie)
      intro hz
      have hg := yhKeep_of q m hm hfirst.mp hsecond.mp i hi' hz
      have hzi : ouLin (ouRow i) m = 0 := by rw [← y4Row_old i hi']; exact hz
      rcases hs i hi hzi with ha|hb|hc'
      · apply hia
        rw [← ha,yHPad,ite_eq_left hg]
      · apply hib
        rw [← hb,yHPad,ite_eq_left hg]
      · apply hic
        rw [← hc',yHPad,ite_eq_left hg]
    · rw [yhV,ite_eq_right hi']
  have hzero := yhK_sound q hq (yHPad q a 0) (yHPad q b 1) (yHPad q c 2)
    (yhPadLt _ _ _ (by omega) (by decide)) (yhPadLt _ _ _ (by omega) (by decide))
    (yhPadLt _ _ _ hc (by decide))
    (yhPadNe _ _ _ _ _ (by omega) (by decide))
    (yhPadNe _ _ _ _ _ (by omega) (by decide))
    (yhPadNe _ _ _ _ _ (by omega) (by decide))
    htr e he hgood (yhV d) hsup (yhOrtho q hq d hfl hfr)
  have hd : ∀ i < 171, ouLin (ouRow i) d = 0 := by
    intro i hi
    have hi' := hzero i (by omega)
    rw [yhV,ite_eq_left (by omega : i < 181)] at hi'
    exact hi'
  intro x hx
  exact sub_eq_zero.mp (o4Full d hd x hx)

theorem y4Upper (h e : ℕ) (hh : 181 ≤ h) (hh' : h < 185) (he : e < 185)
    (hf : (e < 181 ∧ y4Bad e = false) ∨ e = y4Mate h) :
    y4Inj ((y4Table h).erase (y4Row e)) := by
  intro w v hw hv hs
  have heq (i : ℕ) (hi : i < 185) (hih : i ≠ h) (hie : i ≠ e) :
      (ouLin (y4Row i) w)^2 = (ouLin (y4Row i) v)^2 := by
    apply hs
    exact mem_erase.mpr ⟨fun hh => hie (y4InjRow i e hi he hh),
      mem_image_of_mem y4Row (mem_erase.mpr ⟨hih,mem_range.mpr hi⟩)⟩
  let r := if h < 183 then 183 else 181
  have hr : r = 181 ∨ r = 183 := by unfold r; split <;> omega
  have hret : r ≠ h ∧ r+1 ≠ h ∧ r ≠ e ∧ r+1 ≠ e := by
    rcases hf with hu|hu
    · unfold r
      split <;> omega
    · unfold y4Mate at hu
      unfold r
      split at hu <;> split <;> omega
  let e' := if e < 181 then e else 0
  have he' : e' < 181 := by unfold e'; split <;> omega
  have hg : y4Bad e' = false := by
    unfold e'
    split
    · rcases hf with hu|hu
      · exact hu.2
      · unfold y4Mate at hu
        split at hu <;> omega
    · decide +kernel
  refine yhRecover w v hw hv e' he' hg ?_ r hr
    (heq r (by omega) hret.1 hret.2.2.1)
    (heq (r+1) (by omega) hret.2.1 hret.2.2.2)
  intro i hi hie
  apply heq i (by omega) (by omega)
  intro h'
  apply hie
  have hl : e < 181 := by omega
  unfold e'
  rw [h',ite_eq_left hl]
