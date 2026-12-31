import Conjectures.TriangleLogSaving.Lc06.ShiftCore
namespace LC06.Shift

def mark (x : ℕ) : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  (x == u, x == v, common.contains x, hi0.contains x, lo0.contains x,
   hi1.contains x, lo1.contains x, hi2.contains x, lo2.contains x,
   hi3.contains x, lo3.contains x, hi4.contains x, lo4.contains x)

def evalMark (s : Bool) (b : Bits) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool → ℕ
  | (a,z,f,p,q,r,t,g,h,j,l,m,n) =>
      if (if s then z else a) || f || (if (0:Fin 5) ∈ b then p else q) ||
        (if (1:Fin 5) ∈ b then r else t) || (if (2:Fin 5) ∈ b then g else h) ||
        (if (3:Fin 5) ∈ b then j else l) || (if (4:Fin 5) ∈ b then m else n)
      then 1 else 0

lemma mem_branch (x : ℕ) (i : Fin 5) (b : Bits) (l l' : List ℕ) :
    x ∈ (if i ∈ b then l else l') ↔ (if i ∈ b then l.contains x else l'.contains x) = true := by
  by_cases hi : i ∈ b <;> simp [hi]

lemma hit_eq (s : Bool) (b : Bits) (x : ℕ) : hit s x b = evalMark s b (mark x) := by
  cases s <;> simp [hit,Q,T,R,table,evalMark,mark,mem_branch,or_assoc]

lemma liftU {x : ℕ} (h : full.contains x = true) : x ∈ U :=
  List.mem_toFinset.mpr (by simpa using h)

lemma h_152546723 (s : Bool) (b : Bits) : hit s 152546723 b = 1 := by
  have e : mark 152546723 = (false,false,true,false,false,false,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark]

lemma h_209517068 (s : Bool) (b : Bits) : hit s 209517068 b = (if (4:Fin 5) ∈ b then 0 else 1) := by
  have e : mark 209517068 = (false,false,false,false,false,false,false,false,false,false,false,false,true) := by rfl
  rw [hit_eq, e]
  simp [evalMark]

lemma h_248669423 (s : Bool) (b : Bits) : hit s 248669423 b = bit 3 b := by
  have e : mark 248669423 = (false,false,false,false,false,false,false,false,false,true,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_1325027088 (s : Bool) (b : Bits) : hit s 1325027088 b = 1 := by
  have e : mark 1325027088 = (false,false,true,false,false,false,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark]

lemma h_1444343913 (s : Bool) (b : Bits) : hit s 1444343913 b = bit 1 b := by
  have e : mark 1444343913 = (false,false,false,false,false,true,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_1484153738 (s : Bool) (b : Bits) : hit s 1484153738 b = bit 2 b := by
  have e : mark 1484153738 = (false,false,false,false,false,false,false,true,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_1843118169 (s : Bool) (b : Bits) : hit s 1843118169 b = (if s then 1 else 0) := by
  have e : mark 1843118169 = (false,true,false,false,false,false,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark]

lemma h_1890544404 (s : Bool) (b : Bits) : hit s 1890544404 b = bit 4 b := by
  have e : mark 1890544404 = (false,false,false,false,false,false,false,false,false,false,false,true,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_1946633234 (s : Bool) (b : Bits) : hit s 1946633234 b = 1 := by
  have e : mark 1946633234 = (false,false,true,false,false,false,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark]

lemma h_2065950059 (s : Bool) (b : Bits) : hit s 2065950059 b = bit 0 b := by
  have e : mark 2065950059 = (false,false,false,true,false,false,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_2531412069 (s : Bool) (b : Bits) : hit s 2531412069 b = bit 0 b := by
  have e : mark 2531412069 = (false,false,false,true,false,false,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_2629972389 (s : Bool) (b : Bits) : hit s 2629972389 b = bit 1 b := by
  have e : mark 2629972389 = (false,false,false,false,false,true,false,false,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_2718331403 (s : Bool) (b : Bits) : hit s 2718331403 b = (if (4:Fin 5) ∈ b then 0 else 1) := by
  have e : mark 2718331403 = (false,false,false,false,false,false,false,false,false,false,false,false,true) := by rfl
  rw [hit_eq, e]
  simp [evalMark]

lemma h_2775301748 (s : Bool) (b : Bits) : hit s 2775301748 b = bit 4 b := by
  have e : mark 2775301748 = (false,false,false,false,false,false,false,false,false,false,false,true,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

lemma h_3318266289 (s : Bool) (b : Bits) : hit s 3318266289 b = bit 2 b := by
  have e : mark 3318266289 = (false,false,false,false,false,false,false,true,false,false,false,false,false) := by rfl
  rw [hit_eq, e]
  simp [evalMark, bit]

end LC06.Shift
