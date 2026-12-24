import Mathlib

namespace FieldBound
open Encodable

def indexQ (q : ℚ) : ℕ := @encode ℚ Rat.instDenumerable.toEncodable q
def raw (q : ℚ) : ℕ := @encode ℚ Rat.instEncodable q

theorem raw_eq (q : ℚ) : raw q = Nat.pair (Equiv.intEquivNat q.num) q.den := by
  cases q; rfl

theorem code_nat (n : ℕ) : raw n = Nat.pair (2*n) 1 := by
  rw [raw_eq,Rat.num_natCast,Rat.den_natCast]
  rfl

theorem bound_raw (q : ℚ) : raw q ≤ Nat.pair (2*indexQ q) 1 := by
  let S := Set.range raw
  letI : DecidablePred (· ∈ S) := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  letI : Infinite S := Infinite.of_injective (fun x : ℚ => (⟨raw x,x,rfl⟩ : S))
    (fun x y h => @Encodable.encode_injective ℚ Rat.instEncodable _ _ (congrArg Subtype.val h))
  let f : ℕ → S := fun n => ⟨raw n, (n:ℚ),rfl⟩
  have h (n : ℕ) : Nat.Subtype.ofNat S n ≤ f n := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      apply Nat.Subtype.succ_le_of_lt
      apply lt_of_le_of_lt ih
      change raw n < raw (n+1:ℕ)
      rw [code_nat,code_nat]
      exact Nat.pair_lt_pair_left _ (by omega)
  have he : (Nat.Subtype.ofNat S (indexQ q)).val = raw q := by
    let y : S := ⟨raw q,q,rfl⟩
    have he' := @Denumerable.ofNat_encode S (Nat.Subtype.denumerable S) y
    exact congrArg Subtype.val he'
  rw [← code_nat,← he]
  exact h _

def cost (q : ℚ) := Nat.pair (2*indexQ q) 1
def size (l : List ℚ) := l.foldr (fun q n => cost q + n) 0

theorem size_bound {q : ℚ} {l : List ℚ} (hq : q ∈ l) :
    q.num.natAbs ≤ size l ∧ q.den ≤ size l := by
  have hc : cost q ≤ size l := by
    induction l with
    | nil => simp at hq
    | cons b l ih =>
      change cost q ≤ cost b + size l
      rcases List.mem_cons.mp hq with rfl|h
      · omega
      · exact le_trans (ih h) (Nat.le_add_left _ _)
  have hu := (bound_raw q).trans hc
  rw [raw_eq] at hu
  refine ⟨le_trans ?_ ((Nat.left_le_pair _ _).trans hu),(Nat.right_le_pair _ _).trans hu⟩
  generalize q.num = z
  cases z with
  | ofNat n => change n ≤ 2*n; omega
  | negSucc n => change n+1 ≤ 2*n+1; omega

theorem cost_prim : Primrec cost := by
  have hi : Primrec indexQ := Primrec.encode
  exact Primrec.encode.comp ((Primrec.nat_mul.comp (Primrec.const 2) hi).pair (Primrec.const 1))

theorem size_prim : Primrec size := by
  exact Primrec.list_foldr (h:=fun (_ : List ℚ) (p : ℚ × ℕ) => cost p.1+p.2)
    Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (cost_prim.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
end FieldBound
