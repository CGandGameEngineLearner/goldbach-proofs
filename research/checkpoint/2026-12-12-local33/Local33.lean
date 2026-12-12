import Std

/-!
A sharp 33-position, three-hit window for the paired 3,5,7 sieve.
The proof structure and pass predicate adapt the authors' Local24, revision
83e1a5afc6e2bcafe6a7a8c577c14cb608ff2bd6. Independent of Mathlib.
A hit is a local condition, not primality. The two unordered pairs may share
a coordinate value only if they are the same pair, since the sum is fixed.
-/
namespace Local33
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

def ok (x y : Nat) : Bool :=
  x%5 != 0 && x%7 != 0 && y%5 != 0 && y%7 != 0

def pass (x y : Nat) : Bool :=
  x%3 != 0 && y%3 != 0 && ok x y

def test (x y : Nat) : Bool :=
  3 ≤ ((List.range 11).filter (fun j => ok (x+3*j) (y+3*j))).length

theorem table : (List.range 35).all (fun x =>
    (List.range 35).all (fun y => test x y)) = true := by decide +kernel

theorem liftTest (x y : Nat) : test x y = true := by
  have hx := List.all_eq_true.mp table (x%35) (List.mem_range.mpr (by omega))
  have hy := List.all_eq_true.mp hx (y%35) (List.mem_range.mpr (by omega))
  have eq : (fun i => ok (x%35+3*i) (y%35+3*i)) =
      (fun i => ok (x+3*i) (y+3*i)) := by
    funext i
    unfold ok
    have a : (x%35+3*i)%5=(x+3*i)%5 := by omega
    have b : (x%35+3*i)%7=(x+3*i)%7 := by omega
    have c : (y%35+3*i)%5=(y+3*i)%5 := by omega
    have d : (y%35+3*i)%7=(y+3*i)%7 := by omega
    rw [a,b,c,d]
  unfold test at *
  rw [eq] at hy
  exact hy

theorem three (x y : Nat) : ∃ r : Nat, r < 3 ∧
    3 ≤ ((List.range 11).filter (fun j => pass (x+r+3*j) (y+r+3*j))).length := by
  have ex : ∃ r : Nat, r < 3 ∧ (x+r)%3 ≠ 0 ∧ (y+r)%3 ≠ 0 := by
    by_cases h : x%3 ≠ 0 ∧ y%3 ≠ 0
    · exact ⟨0, by omega⟩
    by_cases j : (x+1)%3 ≠ 0 ∧ (y+1)%3 ≠ 0
    · exact ⟨1, by omega⟩
    exact ⟨2, by omega⟩
  obtain ⟨r,hr,hx,hy⟩ := ex
  refine ⟨r,hr,?_⟩
  have eq : (fun i => pass (x+r+3*i) (y+r+3*i)) =
      (fun i => ok (x+r+3*i) (y+r+3*i)) := by
    funext i
    simp [pass,hx,hy]
  rw [eq]
  exact of_decide_eq_true (liftTest (x+r) (y+r))

theorem convert (p q i : Nat) (h : 2*i ≤ q) :
    pass (53*p+i) (52*q+i) = pass (p+2*i) (q-2*i) := by
  have a : (53*p+i)%3 = 0 ↔ (p+2*i)%3 = 0 := by omega
  have b : (53*p+i)%5 = 0 ↔ (p+2*i)%5 = 0 := by omega
  have c : (53*p+i)%7 = 0 ↔ (p+2*i)%7 = 0 := by omega
  have d : (52*q+i)%3 = 0 ↔ (q-2*i)%3 = 0 := by omega
  have e : (52*q+i)%5 = 0 ↔ (q-2*i)%5 = 0 := by omega
  have f : (52*q+i)%7 = 0 ↔ (q-2*i)%7 = 0 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [pass,ok,bne_iff_ne, Bool.and_eq_true,ne_eq,a,b,c,d,e,f]

theorem window (p q : Nat) (h : 64 < q) : ∃ r : Nat, r < 3 ∧
    3 ≤ ((List.range 11).filter (fun j => pass (p+2*(r+3*j)) (q-2*(r+3*j)))).length := by
  obtain ⟨r,hr,ht⟩ := three (53*p) (52*q)
  refine ⟨r,hr,?_⟩
  have e : ((List.range 11).filter (fun j => pass (53*p+r+3*j) (52*q+r+3*j))) =
    ((List.range 11).filter (fun j => pass (p+2*(r+3*j)) (q-2*(r+3*j)))) := by
    apply List.filter_congr
    intro j hj
    have := List.mem_range.mp hj
    rw [Nat.add_assoc, Nat.add_assoc (52*q)]
    exact convert p q _ (by omega)
  rw [← e]
  exact ht

/-- For fixed sum, requiring that one left entry differs from BOTH entries
    of the second hit rules out a repeat as well as the transposed pair. -/
def Separate (p q i k : Nat) : Prop :=
    i < 33 ∧ k < 33 ∧ i%3 = k%3 ∧
    pass (p+2*i) (q-2*i) = true ∧ pass (p+2*k) (q-2*k) = true ∧
    p+2*i ≠ p+2*k ∧ p+2*i ≠ q-2*k

theorem unordered (p q : Nat) (h : 64 < q) : ∃ i k, Separate p q i k := by
  obtain ⟨r,hr,ht⟩ := window p q h
  let f := fun j => pass (p+2*(r+3*j)) (q-2*(r+3*j))
  let xs := (List.range 11).filter f
  have hl : 3 ≤ xs.length := ht
  have nd : xs.Nodup := List.nodup_range.filter f
  have good : ∀ j ∈ xs, j < 11 ∧ f j = true := by
    intro j hj
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp hm,hf⟩
  match xs with
  | [] | [_] | [_,_] => simp at hl
  | a::b::c::ys =>
    have ⟨ha,fa⟩ := good a (by simp)
    have ⟨hb,fb⟩ := good b (by simp)
    have ⟨hc,fc⟩ := good c (by simp)
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have ab : a ≠ b := nd.1.1
    have ac : a ≠ c := nd.1.2.1
    have bc : b ≠ c := nd.2.1.1
    by_cases hswap : p+2*(r+3*a) = q-2*(r+3*b)
    · exact ⟨r+3*a, r+3*c, by omega, by omega, by omega, fa, fc, by omega, by omega⟩
    · exact ⟨r+3*a, r+3*b, by omega, by omega, by omega, fa, fb, by omega, hswap⟩

theorem tight : ((List.range 32).filter (fun i => pass (115+2*i) (177-2*i))) = [14,17] := by decide
theorem tightSwap : 115 + 2*14 = 177 - 2*17 ∧ 115 + 2*17 = 177 - 2*14 := by decide
theorem last : ((List.range 33).filter (fun i => pass (115+2*i) (177-2*i))) = [14,17,32] := by decide
theorem noSeparate32 : ¬ ∃ i k : Nat, i < 32 ∧ k < 32 ∧
    pass (115+2*i) (177-2*i) = true ∧ pass (115+2*k) (177-2*k) = true ∧
    115+2*i ≠ 115+2*k ∧ 115+2*i ≠ 177-2*k := by
  rintro ⟨i,k,hi,hk,fi,fk,ne1,ne2⟩
  have mi : i ∈ ((List.range 32).filter (fun t => pass (115+2*t) (177-2*t))) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi,fi⟩
  have mk : k ∈ ((List.range 32).filter (fun t => pass (115+2*t) (177-2*t))) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk,fk⟩
  rw [tight] at mi mk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mk
  omega
#print axioms noSeparate32
#print axioms window
#print axioms unordered
#print axioms tight
#print axioms tightSwap
#print axioms last
end Local33
