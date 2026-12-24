import Mathlib
import Conjectures.TriangleLogSaving.Jd05.Dual
import Conjectures.TriangleLogSaving.Jd05.Scene

/-
A rank certificate for the first 175 rows of JD05. Two non-erased changes can be
chosen to intersect. For each such pair we pack all completions into a
rectangular array of signed digits. We use the dual data, row encoding
and expansion lemmas from the approved JD05 proof, and its high-bit lemma.
-/
namespace PrefixRank
open Finset

def N : ℕ := 175
def base : ℤ := 2^104

def pack (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :=
  (List.range n).foldr (fun i z => f i + b*z) 0

def component (p : Fin 4) (i : ℕ) : ℤ := Extra.vec i p.castSucc

def lane (p : Fin 4) := pack base N (component p)
def stripe (p : Fin 4) := pack (base ^ N) N (component p)
def wedge (p q : Fin 4) := lane p * stripe q - lane q * stripe p

def minor2 (a b c d : ℤ) := a*d-b*c
def ext2 (u v : Fin 4 → ℤ) (p q : Fin 4) := minor2 (u p) (u q) (v p) (v q)

def cross (g h : Fin 4 → Fin 4 → ℤ) :=
  g 0 1*h 2 3 - g 0 2*h 1 3 + g 0 3*h 1 2 + g 1 2*h 0 3 - g 1 3*h 0 2 + g 2 3*h 0 1

def col (i : ℕ) (p : Fin 4) := component p i
def det (i j k l : ℕ) := cross (ext2 (col i) (col j)) (ext2 (col k) (col l))
def rectangle (i j : ℕ) := cross (ext2 (col i) (col j)) wedge

def digits (gap n : ℕ) := ((2:ℕ)^(104*gap*n)-1) / (2^(104*gap)-1)
def heads := digits 1 (N*N) * 2^103
def marked (i j : ℕ) : ℕ := 1 <<< (104*(i+N*j))
def line (i : ℕ) :=
  ((digits N N) <<< (104*i)) ||| ((digits 1 N) <<< (104*(N*i)))
def except (i j : ℕ) (xs : List (ℕ × ℕ)) :=
  line i ||| line j ||| digits (N+1) N |||
    xs.foldr (fun a z => marked a.1 a.2 ||| marked a.2 a.1 ||| z) 0
def pass (i j : ℕ) (xs : List (ℕ × ℕ)) :=
  let d := rectangle i j
  let b : ℤ := heads
  let ex := except i j xs <<< 103
  let seen := (b+d).toNat &&& (b-d).toNat &&& heads
  decide ((seen ||| ex) = ex)


lemma pack_eq (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    pack b n f = ∑ i ∈ range n, b^i*f i := by
  suffices ∀ z : ℤ, (List.range n).foldr (fun i u => f i + b*u) z =
      (∑ i ∈ range n, b^i*f i) + b^n*z by simpa [pack] using this 0
  induction n with
  | zero => simp
  | succ n ih =>
    intro z
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
      ih, sum_range_succ, pow_succ]
    ring

def code (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, base^i*f i
def half : ℤ := 2^103

lemma code_size {n : ℕ} {f : ℕ → ℤ} (hf : ∀ i < n, 0 ≤ f i ∧ f i < base) :
    0 ≤ code n f ∧ code n f < base^n := by
  have hp : 0 < base := by decide
  induction n with
  | zero => simp [code]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih fun i hi => hf i (by omega)
    obtain ⟨lo,up⟩ := hf n (Nat.lt_succ_self _)
    rw [code,sum_range_succ,pow_succ,← code]
    constructor
    · exact add_nonneg hl (mul_nonneg (by positivity) lo)
    have ht := mul_le_mul_of_nonneg_left (show f n ≤ base-1 by omega)
      (show 0 ≤ base^n by positivity)
    linarith

lemma code_split {n k : ℕ} (hk : k < n) (f : ℕ → ℤ) :
    ∃ z : ℤ, code n f = code k f + base^k * f k + base^(k+1) * z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n from hk)
  refine ⟨code m (fun i => f (k+1+i)), ?_⟩
  unfold code
  rw [sum_range_add,sum_range_succ,mul_sum]
  simp only [pow_add, mul_assoc]

lemma code_bit {n k : ℕ} {f : ℕ → ℤ} (hk : k < n)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < base) (he : f k = half) :
    (code n f).toNat.testBit (104*k + 103) = true := by
  obtain ⟨z,hz⟩ := code_split hk f
  have h := code_size (n:=k) (f:=f) (fun i hi => hf i (hi.trans hk))
  have p : (2:ℤ)^(104*k+103) = base^k * half := by rw [pow_add,pow_mul]; rfl
  apply Extra.upper_bit (h:=z) (y:=code k f + base^k*f k) (code_size hf).1
  · rw [hz,p,pow_succ,show base = 2*half by decide]
    ring
  · rw [p,he];exact le_add_of_nonneg_left h.1
  · rw [p,he]
    have lo := mul_le_mul_of_nonneg_left (show 1 ≤ half by decide)
      (show 0 ≤ base^k by exact pow_nonneg (by decide) _)
    linarith [h.2]


def flatten (f : ℕ → ℕ → ℤ) (t : ℕ) := f (t % N) (t / N)
def grid (f : ℕ → ℕ → ℤ) :=
  ∑ l ∈ range N, ∑ k ∈ range N, (base^l)^N * base^k * f k l

lemma at_slot (f : ℕ → ℕ → ℤ) {k : ℕ} (hk : k < N) (l : ℕ) :
    flatten f (N*l+k) = f k l := by
  unfold flatten
  congr 1 <;> unfold N at * <;> omega

lemma grid_eq (f : ℕ → ℕ → ℤ) :
    code (N*N) (flatten f) = grid f := by
  suffices ∀ t : ℕ, code (N*t) (flatten f) =
      ∑ l ∈ range t, ∑ k ∈ range N, (base^l)^N * base^k * f k l from this N
  intro t
  induction t with
  | zero => simp [code]
  | succ t ih =>
    rw [Nat.mul_succ, code,sum_range_add,← code,ih,sum_range_succ]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [at_slot f (mem_range.mp hk),pow_add,mul_comm N t,pow_mul]

lemma wedge_eq (p q : Fin 4) :
    wedge p q = grid (fun k l => ext2 (col k) (col l) p q) := by
  simp only [wedge,lane,stripe,pack_eq,grid,mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [ext2,minor2,col,← pow_mul,mul_comm N l]
  ring

lemma cross_sum {α : Type} (I : Finset α) (w : α → ℤ)
    (g : Fin 4 → Fin 4 → ℤ) (v : α → Fin 4 → Fin 4 → ℤ) :
    cross g (fun p q => ∑ i ∈ I, w i * v i p q) = ∑ i ∈ I, w i * cross g (v i) := by
  simp only [cross, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma rect_eq (i j : ℕ) : rectangle i j = code (N*N) (flatten (det i j)) := by
  rw [grid_eq,rectangle]
  have eq : wedge = fun p q => ∑ l ∈ range N, (base^l)^N *
      ∑ k ∈ range N, base^k * ext2 (col k) (col l) p q := by
    funext p q
    rw [wedge_eq]
    simp only [grid, mul_sum, mul_assoc]
  rw [eq,cross_sum _ _ _ (fun l p q => ∑ k ∈ range N, base^k * ext2 (col k) (col l) p q)]
  refine sum_congr rfl fun l _ => ?_
  rw [cross_sum _ _ _ (fun k => ext2 (col k) (col l)),mul_sum]
  simp only [det, mul_assoc]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma coord : ∀ i : Fin N, ∀ p : Fin 4, |col i p| ≤ 2^23 := by decide +kernel

lemma two_minor {i j : ℕ} (hi : i < N) (hj : j < N) (p q : Fin 4) :
    |ext2 (col i) (col j) p q| ≤ 2^47 := by
  have prod (x y : Fin 4) : |col i x * col j y| ≤ 2^46 := by
    rw [abs_mul, show (2:ℤ)^46 = 2^23 * 2^23 by decide]
    exact mul_le_mul (coord ⟨_,hi⟩ x) (coord ⟨_,hj⟩ y) (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add (prod p q) (prod q p)).trans (by decide))

lemma bound {i j k l : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hl : l < N) :
    |det i j k l| < half := by
  have pair (p q u v : Fin 4) :
      |ext2 (col i) (col j) p q * ext2 (col k) (col l) u v| ≤ 2^94 := by
    rw [abs_mul,show (2:ℤ)^94 = 2^47 * 2^47 by decide]
    exact mul_le_mul (two_minor hi hj p q) (two_minor hk hl u v) (abs_nonneg _) (by norm_num)
  unfold det cross
  apply lt_of_le_of_lt (abs_add_le _ _)
  apply lt_of_le_of_lt (add_le_add (abs_sub _ _) (pair ..))
  apply lt_of_le_of_lt (add_le_add (add_le_add (abs_add_le _ _) (pair ..)) le_rfl)
  apply lt_of_le_of_lt (add_le_add (add_le_add (add_le_add (abs_add_le _ _) (pair ..)) le_rfl) le_rfl)
  apply lt_of_le_of_lt (add_le_add (add_le_add (add_le_add (add_le_add
    ((abs_sub _ _).trans (add_le_add (pair ..) (pair ..))) (pair ..)) le_rfl) le_rfl) le_rfl)
  decide

lemma digits_sum {d : ℕ} (h : 0 < d) (t : ℕ) :
    digits d t = ∑ i ∈ range t, (2^(104*d))^i := by
  rw [Nat.geomSum_eq (Nat.le_self_pow (by omega : 104*d ≠ 0) 2),← pow_mul]
  rfl

lemma heads_aux (n : ℕ) : ((digits 1 n * 2^103 : ℕ) : ℤ) = code n (fun _ => half) := by
  rw [digits_sum (by decide)]
  push_cast
  simp only [code,base,half,sum_mul]
  rfl

lemma heads_eq : (heads : ℤ) = code (N*N) (fun _ => half) := heads_aux _


lemma both_bits {k n : ℕ} {f : ℕ → ℤ} (hk : k < n) (hf : ∀ i < n, |f i| < half)
    (hz : f k = 0) :
    let b := code n (fun _ => half)
    ((b + code n f).toNat &&& (b - code n f).toNat &&& b.toNat).testBit (104*k+103) =
      true := by
  have B : base = half + half := by decide
  have l : code n (fun _ => half) + code n f = code n (fun i => half + f i) := by
    simp only [code,mul_add,sum_add_distrib]
  have r : code n (fun _ => half) - code n f = code n (fun i => half - f i) := by
    simp only [code,mul_sub,sum_sub_distrib]
  dsimp only
  rw [Nat.testBit_and,Nat.testBit_and,l,r]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact code_bit hk (fun i hi => by have := abs_lt.mp (hf i hi);omega) (by simp [hz])
  · exact code_bit hk (fun i hi => by have := abs_lt.mp (hf i hi);omega) (by simp [hz])
  exact code_bit hk (fun _ _ => by decide) rfl

lemma slot_zero {i j k l : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) (hl : l < N)
    (hd : det i j k l = 0) :
    let b := (heads : ℤ)
    ((b + rectangle i j).toNat &&& (b - rectangle i j).toNat &&& heads).testBit
      (104*(N*l+k)+103) = true := by
  have h : N*l+k < N*N := by unfold N at *;omega
  have hf : ∀ t < N*N, |flatten (det i j) t| < half := by
    intro t ht
    exact bound hi hj (Nat.mod_lt _ (by decide)) (by unfold N at *;omega)
  have hp := both_bits h hf (by rw [at_slot _ hk,hd])
  rw [← heads_eq, ← rect_eq] at hp
  simpa only [Int.toNat_natCast] using hp

lemma digits_test {d n k : ℕ} (hd : 0 < d) (h : (digits d n).testBit k = true) :
    ∃ i < n, k = 104*d*i := by
  have H : 1 < (2:ℕ)^(104*d) := Nat.le_self_pow (by omega : 104*d ≠ 0) 2
  induction n generalizing k with
  | zero => simp [digits_sum hd] at h
  | succ n ih =>
    have eq : digits d (n+1) = 2^(104*d)*digits d n + 1 := by
      rw [digits_sum hd,digits_sum hd,sum_range_succ',mul_sum,pow_zero]
      simp only [pow_succ']
    rw [eq,Nat.testBit_two_pow_mul_add _ H] at h
    split at h
    · have : k = 0 := by
        have h' : ((2:ℕ)^0).testBit k = true := by simpa using h
        rw [Nat.testBit_two_pow] at h'
        exact (of_decide_eq_true h').symm
      exact ⟨0,by omega,by simp [this]⟩
    · obtain ⟨i,hi,eq'⟩ := ih h
      exact ⟨i+1,by omega,by rw [Nat.mul_succ];omega⟩


lemma mark_test {a b k l : ℕ} (ha : a < N) (hk : k < N)
    (h : (marked a b).testBit (104*(N*l+k)) = true) : k = a ∧ l = b := by
  unfold marked at h
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
  have := of_decide_eq_true h
  unfold N at *;omega

lemma list_test {k l : ℕ} {xs : List (ℕ × ℕ)}
    (hx : ∀ t ∈ xs, t.1 < N ∧ t.2 < N) (hk : k < N)
    (h : (xs.foldr (fun a z => marked a.1 a.2 ||| marked a.2 a.1 ||| z) 0).testBit
      (104*(N*l+k)) = true) : (k,l) ∈ xs ∨ (l,k) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons t ts ih =>
    obtain ⟨ha,hb⟩ := hx t List.mem_cons_self
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · obtain ⟨rfl,rfl⟩ := mark_test ha hk h
      simp
    · obtain ⟨rfl,rfl⟩ := mark_test hb hk h
      simp
    · have := ih (fun a h => hx a (List.mem_cons_of_mem _ h)) h
      simp only [List.mem_cons]
      tauto

lemma line_test {i k l : ℕ} (hi : i < N) (hk : k < N)
    (h : (line i).testBit (104*(N*l+k)) = true) : k = i ∨ l = i := by
  simp only [line,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hb,h⟩|⟨hb,h⟩
  · obtain ⟨x,hx,ex⟩ := digits_test (by decide) h
    unfold N at *;omega
  · obtain ⟨x,hx,ex⟩ := digits_test (by decide) h
    unfold N at *;omega

theorem hit {i j k l : ℕ} {xs : List (ℕ × ℕ)}
    (hi : i < N) (hj : j < N) (hk : k < N) (hl : l < N)
    (ik : k ≠ i) (jk : k ≠ j) (il : l ≠ i) (jl : l ≠ j) (kl : k ≠ l)
    (hx : ∀ t ∈ xs, t.1 < N ∧ t.2 < N) (ok : pass i j xs = true) (hd : det i j k l = 0) :
    (k,l) ∈ xs ∨ (l,k) ∈ xs := by
  have h := slot_zero hi hj hk hl hd
  unfold pass at ok
  have t := congrArg (fun n : ℕ => n.testBit (104*(N*l+k)+103)) (of_decide_eq_true ok)
  dsimp only at t h
  rw [Nat.testBit_or,h,Bool.true_or,eq_comm,Nat.testBit_shiftLeft] at t
  simp only [Nat.add_sub_cancel, Bool.and_eq_true] at t
  have hm := t.2
  simp only [except,Nat.testBit_or,Bool.or_eq_true] at hm
  rcases hm with ((w|w)|w)|w
  · exact ((line_test hi hk w).elim ik il).elim
  · exact ((line_test hj hk w).elim jk jl).elim
  · obtain ⟨x,hx,ex⟩ := digits_test (by decide) w
    unfold N at *;omega
  exact list_test hx hk w

def exits : ℕ → ℕ → List (ℕ × ℕ)
  | 0,9 => [(24,50)]
  | 9,24 => [(0,50)]
  | 9,50 => [(0,24)]
  | 1,14 => [(47,168)]
  | 1,168 => [(14,47)]
  | 2,14 => [(53,95)]
  | 2,95 => [(14,53)]
  | 2,50 => [(115,132)]
  | 2,115 => [(50,132)]
  | 3,15 => [(47,103)]
  | 6,117 => [(27,53)]
  | 27,117 => [(6,53)]
  | 53,117 => [(6,27)]
  | 6,52 => [(77,149)]
  | 6,77 => [(52,149)]
  | 9,10 => [(87,109)]
  | 10,109 => [(9,87)]
  | 9,84 => [(58,99)]
  | 9,99 => [(58,84)]
  | 10,152 => [(53,105)]
  | 14,99 => [(11,91)]
  | 94,107 => [(19,138)]
  | 20,25 => [(93,109)]
  | 25,109 => [(20,93)]
  | 22,93 => [(76,151)]
  | 22,121 => [(87,149)]
  | 22,149 => [(87,121)]
  | 24,138 => [(50,129)]
  | 47,97 => [(28,38),(28,111),(31,152),(38,111),(55,140),(87,121)]
  | 28,94 => [(110,170)]
  | 30,39 => [(87,170)]
  | 129,170 => [(30,47),(30,103),(30,108),(30,122),(30,171),(47,103),(47,108),(47,122),(47,171),(103,108),(103,122),(103,171),(108,122),(108,171),(122,171)]
  | 114,126 => [(30,109),(104,139),(104,160),(139,160)]
  | 114,137 => [(30,132)]
  | 132,137 => [(30,114)]
  | 97,152 => [(31,47)]
  | 31,120 => [(51,65),(51,84),(65,84)]
  | 98,99 => [(31,52),(31,69),(31,109),(31,140),(31,153),(31,171),(52,69),(52,109),(52,140),(52,153),(52,171),(69,109),(69,140),(69,153),(69,171),(109,140),(109,153),(109,171),(140,153),(140,171),(153,171)]
  | 93,127 => [(31,133),(66,112)]
  | 131,136 => [(31,97),(31,122),(31,168),(97,122),(97,168),(122,168)]
  | 65,155 => [(33,92),(35,138),(119,144),(124,165)]
  | 66,156 => [(33,68)]
  | 33,151 => [(119,131),(119,155),(119,166),(119,173),(131,155),(131,166),(131,173),(155,166),(155,173),(166,173)]
  | 76,166 => [(34,111)]
  | 35,97 => [(37,38),(37,74),(38,74)]
  | 48,89 => [(35,88),(35,143),(88,143)]
  | 127,143 => [(35,168),(120,173)]
  | 63,131 => [(37,150)]
  | 69,102 => [(37,125),(65,124),(98,154)]
  | 93,147 => [(37,139)]
  | 139,147 => [(37,93)]
  | 99,149 => [(37,110)]
  | 38,149 => [(59,132)]
  | 92,119 => [(39,74),(101,166)]
  | 93,171 => [(40,172),(65,135),(92,116)]
  | 52,70 => [(42,49),(67,97)]
  | 52,128 => [(42,115)]
  | 89,119 => [(42,70)]
  | 163,165 => [(43,129),(123,143)]
  | 44,80 => [(62,147)]
  | 93,164 => [(44,166),(63,148),(67,76)]
  | 115,137 => [(46,72)]
  | 97,140 => [(47,55),(59,112)]
  | 47,83 => [(100,103),(100,131),(103,131)]
  | 87,166 => [(47,103)]
  | 47,116 => [(88,93)]
  | 100,168 => [(47,112)]
  | 81,87 => [(49,53),(49,70),(49,88),(49,115),(49,132),(49,163),(53,70),(53,88),(53,115),(53,132),(53,163),(70,88),(70,115),(70,132),(70,163),(88,115),(88,132),(88,163),(115,132),(115,163),(132,163)]
  | 87,163 => [(49,53),(49,70),(49,81),(49,88),(49,115),(49,132),(53,70),(53,81),(53,88),(53,115),(53,132),(70,81),(70,88),(70,115),(70,132),(81,88),(81,115),(81,132),(88,115),(88,132),(115,132)]
  | 52,67 => [(70,97),(133,161)]
  | 94,95 => [(52,119),(143,151)]
  | 53,68 => [(124,128)]
  | 102,107 => [(53,76)]
  | 145,165 => [(53,149)]
  | 134,140 => [(59,76),(143,152)]
  | 60,121 => [(85,143)]
  | 60,143 => [(85,121)]
  | 121,143 => [(60,85)]
  | 118,127 => [(61,76)]
  | 63,104 => [(72,84)]
  | 72,84 => [(63,104)]
  | 102,124 => [(65,69)]
  | 81,86 => [(65,170)]
  | 124,165 => [(65,155)]
  | 66,99 => [(133,173)]
  | 126,127 => [(70,92)]
  | 128,172 => [(70,151)]
  | 71,133 => [(98,165)]
  | 71,174 => [(108,118)]
  | 77,173 => [(102,146)]
  | 78,112 => [(127,167)]
  | 127,167 => [(78,112)]
  | 79,112 => [(102,140)]
  | 165,171 => [(79,114)]
  | 132,159 => [(81,93)]
  | 113,132 => [(81,165)]
  | 126,160 => [(84,109),(104,114),(104,139),(114,139),(137,172)]
  | 114,115 => [(85,138)]
  | 138,158 => [(85,121)]
  | 87,159 => [(95,167),(95,171),(167,171)]
  | 91,160 => [(116,166)]
  | 95,138 => [(92,174)]
  | 92,135 => [(100,128)]
  | 92,101 => [(119,166)]
  | 93,123 => [(116,137)]
  | 93,122 => [(143,158)]
  | 138,164 => [(94,173)]
  | 97,138 => [(100,159)]
  | 99,168 => [(158,161)]
  | 102,110 => [(126,133)]
  | 110,126 => [(102,133)]
  | 154,155 => [(103,119)]
  | 108,114 => [(104,158)]
  | 105,132 => [(108,153)]
  | 105,153 => [(108,132)]
  | 108,121 => [(122,126)]
  | 110,136 => [(148,166)]
  | 133,166 => [(115,142),(116,172)]
  | 117,147 => [(121,160)]
  | 118,126 => [(162,166)]
  | _,_ => []
def linked (i j : ℕ) := (Extra.rb i &&& Extra.rb j) ≠ 0
instance (i j : ℕ) : Decidable (linked i j) := by unfold linked; infer_instance

/- Three coordinates meeting every exceptional null direction. Rows of a
   rational left inverse are recorded up to scaling and checked below. -/
def witness : ℕ → List ℤ
  | 35 => [164099,108517,288957,137001,146153,126007,188373,67145,32251,300647,117097,208981,167765,85579,267075,58451,139863,156229,168895,287143,132337,210911,199555,340791,161439,88347,160011,247671,39936,-53424,-131326,-10024,16856,21040,-100982,3856,34542,-161648,17404,22328,-63234,77330,-143286,-44828,104774,-128252,-1692,-164470,-6914,-82126,-86766,-156458,-86826,176838,-5838,-56946,-6482,68618,-110926,51992,-79678,73518,-2548,18628,27802,-187838,105396,-187876,-161736,108410,-118274,41686,-25522,64198,774,-169872,-11770,-67590,27586,-6090,-1818,19538,-7802,-142816,50440,39272,-71690,-25644,55620,74390,-23260,103226,115390,-108768,-7164,14366,-35460,143188,-143320,103260,57436,-12242,2698,-216216,54410,-65358,-93352,-219862,-39480,22486,-62276,-17338,-121912,-48896,-144076,62230,-61084,-98670,-21192,43544,92096,-92300,-26266,-55182,-64536,40788,-88236,32038,75880,61876,-74932,-123154,98998,-62912,-104068,-197476,17118,4050,-100990,-96628,-11450,-7476,-103772,24686,59494,-31670,-59128,110692,104490,-158856,-25676,-48764,-53986,92600,-121954,120128,-87558,-30950,43480,-174366,27598,-62190,-91926,-177350,-7298,93890,2132,-54300,-31092,-35750,-178182,0,0,0,0]
  | 50 => [5510557,5456239,3148219,4046215,2377691,5510073,5994623,1396447,5999419,3194991,4264477,1904119,9091849,9915529,2295785,4798285,4289799,5745869,672625,-4051,4495389,4480429,4179579,1158671,1455429,3878399,2791533,9758735,-147290,88396,876876,-612282,530178,237974,-3500442,891110,809622,-609202,1302862,727276,-5456792,-3291552,-3240952,50226,-3202650,1506384,2167396,5011028,-3346860,-3789852,376266,611314,3996520,-1274944,729630,-6023182,-5971328,-2677422,-2317876,-1027246,-120648,-2003562,-946374,3137464,-5387734,-1170268,-1564354,2546258,-2980846,-6254094,2278562,-3595944,-1069222,-3508252,2664640,2411310,144936,-3659810,-2088944,3419394,2519000,-3264646,1164966,-5608834,-2671812,-344014,1695474,1557336,1304182,-716034,-381106,407572,-3611696,-1181884,1970298,289102,-4917088,-6307994,763972,-617518,-862378,-1107854,2325158,4405830,-2004222,-664928,-180796,2266528,2233044,-2283534,541376,-6973714,-1270500,-3213364,887040,611798,68794,-1690546,-1264318,3721982,12122,178750,912318,1966976,-6458848,-5268142,174108,-937486,-1058442,-2562670,872586,4039970,507232,-616396,-1022032,3699102,4024438,-1510674,889152,-5938262,-3601730,-659186,-1532696,1383998,-976668,-4314794,-2929894,842402,-833514,50446,-1743126,344102,-3183598,-6360684,3150906,-1208702,-109692,-1073776,1094170,3694702,762806,-707652,822096,118008,3731662,729124,-241956,-4467364,-1875764,-1490632,-272096,0,0,0,0]
  | 99 => [4144465,-2068863,3902245,1521823,1181769,2531799,2186091,328367,1461015,3528883,-711507,-2483277,6855459,2287467,387723,-867817,2076003,-830571,761987,4009803,3672125,2316111,4778879,4227009,-41079,1040265,827701,4714111,-2928640,2236828,-1957670,-309122,2151226,-1568402,-3087744,1449096,828784,291412,2212914,5341028,-6059680,-1061038,1568138,2421452,-705012,1433454,353298,-214764,-4026396,-1516152,-3111504,-2916210,789602,1549020,1039368,-3082530,-2911986,2786894,-1314302,1408330,-4140664,-272118,517946,1893936,-2293500,-2830784,1134056,2189330,-6171176,-513216,396110,661452,2049894,4435398,630894,-1830642,-715924,-4135714,-4340622,140976,1890658,-490446,3450106,-1344288,-5023304,3028784,-1109900,-182402,1193214,1370336,-102542,2006312,-82742,-1803648,3123164,3632728,-4810982,400136,832040,1749132,1187384,2094774,-834570,-1029886,-2742102,-861124,-5353678,-737044,1290674,-1521630,-42922,-1835724,-3870526,2108524,-1863136,683012,-2982826,-1703702,1783298,805354,-921382,477906,1951642,4199492,-5734982,-316910,587378,604912,675290,2542716,-133562,-2480544,-485188,385748,-4109402,-2378684,2564980,-602624,-514822,-2133604,-2318448,4139322,-972994,2111868,-2401806,-1752520,159192,338184,-1244496,-1721610,1169784,3856182,-5489902,-117876,1939410,2524170,1301718,2091386,1523170,-2952796,-750420,-635008,-3344352,-1766160,3260334,-59664,-818532,-1595638,-2151468,1297296,-2367332,0,0,0,0]
  | _ => []

def probe (x i : ℕ) : ℤ := (witness x).getD i 0


def anchor : Finset ℕ := {35,50,99}
def pool (x : ℕ) := ∑ i ∈ Extra.I, probe x i
def weight (x t : ℕ) := pool x - 2 * ∑ i ∈ Extra.points t, probe x i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma coordinate_checks : ∀ x ∈ anchor, probe x 175 = 0 ∧
    ∀ t ∈ JRSeven.D, t ≠ x → weight x t = 0 := by decide +kernel

def rel (d : ℕ → ℝ) (f : ℕ → ℤ) : Prop :=
  ∑ i ∈ range N, (f i : ℝ) * Extra.score d i = 0

lemma tail_rel (d : ℕ → ℝ) (f : ℕ → ℤ) (h : f 175 = 0)
    (he : ∑ i ∈ Extra.I, (f i : ℝ)*Extra.score d i = 0) : rel d f := by
  change ∑ i ∈ range (175+1), (f i : ℝ)*Extra.score d i = 0 at he
  rw [sum_range_succ,h,Int.cast_zero,zero_mul,add_zero] at he
  exact he

lemma col_rel (d : ℕ → ℝ) (p : Fin 4) : rel d (component p) :=
  tail_rel d _ ((by decide +kernel : ∀ q : Fin 4, component q 175 = 0) p)
    (Extra.annihilate _ _)

lemma probe_rel (d : ℕ → ℝ) {x : ℕ} (hx : x ∈ anchor) (zero : d x = 0) :
    rel d (probe x) := by
  obtain ⟨last,h⟩ := coordinate_checks x hx
  refine tail_rel d _ last ?_
  have he (i : ℕ) :
      (probe x i : ℝ) * Extra.score d i = ∑ t ∈ JRSeven.D,
        ((probe x i:ℝ) - 2 * if Extra.hit t i then (probe x i : ℝ) else 0) * d t := by
    simp only [Extra.score,Extra.R,sum_filter,sub_mul,mul_sub,ite_mul,zero_mul,sum_sub_distrib,
      mul_assoc,← mul_sum]
    rw [mul_left_comm (probe x i : ℝ) 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  by_cases e : t = x
  · simp [e,zero]
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
  have eq := h t ht e
  unfold weight pool at eq
  rw [← Extra.point_eq ht,Extra.traceCol] at eq
  exact mul_eq_zero_of_left (by exact_mod_cast eq) _


def co (b c d : Fin 4 → ℤ) (x y z : Fin 4) : ℤ :=
  b x * ext2 c d y z - b y * ext2 c d x z + b z * ext2 c d x y

set_option maxHeartbeats 1000000 in
theorem column_det (a b c d : Fin 4 → ℤ) {w x y z : ℝ} (hw : w ≠ 0)
    (h : ∀ p, (a p : ℝ)*w + (b p : ℝ)*x + (c p : ℝ)*y + (d p : ℝ)*z = 0) :
    cross (ext2 a b) (ext2 c d) = 0 := by
  suffices (cross (ext2 a b) (ext2 c d) : ℝ) * w = 0 by
    exact_mod_cast (mul_eq_zero.mp this).resolve_right hw
  have e (p q r : Fin 4) : (co b c d p q r : ℝ) =
      (b p:ℝ)*(c q*d r-c r*d q) - b q*(c p*d r-c r*d p) + b r*(c p*d q-c q*d p) := by
    simp only [co,ext2,minor2]
    push_cast
    ring
  unfold cross ext2 minor2
  push_cast
  linear_combination (norm := (simp only [e]; ring)) (co b c d 1 2 3:ℝ) * h 0 - (co b c d 0 2 3:ℝ) * h 1 +
    (co b c d 0 1 3:ℝ) * h 2 - (co b c d 0 1 2:ℝ) * h 3


theorem det_pair (a b c d : Fin 4 → ℤ) {w x y z : ℝ} (key : w ≠ 0 ∨ x ≠ 0)
    (h : ∀ p, (a p : ℝ)*w + (b p : ℝ)*x + (c p : ℝ)*y + (d p : ℝ)*z = 0) :
    cross (ext2 a b) (ext2 c d) = 0 := by
  rcases key with hw|hx
  · exact column_det a b c d hw h
  have hs := column_det b a c d (x:=w) (y:=y) (z:=z) hx (fun p => by
    rw [add_comm ((b p:ℝ)*x)]; exact h p)
  have H : cross (ext2 a b) (ext2 c d) = -cross (ext2 b a) (ext2 c d) := by
    unfold cross ext2 minor2
    ring
  rw [H,hs,neg_zero]

variable {i j k l : ℕ}
structure Four (i j k l : ℕ) : Prop where
  hi : i < N
  hj : j < N
  hk : k < N
  hl : l < N
  ij : i ≠ j
  ki : k ≠ i
  kj : k ≠ j
  li : l ≠ i
  lj : l ≠ j
  kl : k ≠ l

noncomputable def supp (d : ℕ → ℝ) := (range N).filter fun i => Extra.score d i ≠ 0

lemma relation {d : ℕ → ℝ} {f : ℕ → ℤ} (r : rel d f) (q : Four i j k l)
    (hs : supp d ⊆ {i,j,k,l}) :
    (f i:ℝ)*Extra.score d i + (f j:ℝ)*Extra.score d j +
      (f k:ℝ)*Extra.score d k + (f l:ℝ)*Extra.score d l = 0 := by
  have sub : ({i,j,k,l} : Finset ℕ) ⊆ range N := by
    simp [insert_subset_iff,q.hi,q.hj,q.hk,q.hl]
  unfold rel at r
  replace r := (sum_subset sub (f:=fun a => (f a:ℝ)*Extra.score d a) (by
    intro a ha n
    exact mul_eq_zero_of_right _ (by_contra fun e => n (hs (mem_filter.mpr ⟨ha,e⟩))))).trans r
  simpa [q.ij,q.ki.symm,q.kj.symm,q.li.symm,q.lj.symm,q.kl,add_assoc] using r


def expand (f : ℕ → ℤ) (i : ℕ) (p : Fin 4) : ℤ :=
  if p = 3 then f i else component p i + component 3 i

def exam (i j k l : ℕ) (f : ℕ → ℤ) :=
  cross (ext2 (expand f i) (expand f j)) (ext2 (expand f k) (expand f l))

lemma rank_zero {d : ℕ → ℝ} (q : Four i j k l) (hs : supp d ⊆ {i,j,k,l})
    (key : Extra.score d i ≠ 0 ∨ Extra.score d j ≠ 0) : det i j k l = 0 :=
  det_pair _ _ _ _ key (fun p => relation (col_rel d p) q hs)

lemma exam_zero {d : ℕ → ℝ} (q : Four i j k l) (hs : supp d ⊆ {i,j,k,l})
    (key : Extra.score d i ≠ 0 ∨ Extra.score d j ≠ 0) {f} (hf : rel d f) : exam i j k l f = 0 := by
  refine det_pair _ _ _ _ key fun p => relation (f:=fun a => expand f a p) ?_ q hs
  by_cases e : p = 3
  · simpa only [expand,e,ite_true] using hf
  unfold rel
  simp only [expand,ite_eq_right e,Int.cast_add,add_mul,sum_add_distrib]
  exact add_eq_zero_iff_eq_neg.mpr ((col_rel d p).trans (by rw [show
    (∑ i ∈ range N, (component 3 i : ℝ)*Extra.score d i) = 0 from col_rel d 3, neg_zero]))

def basis (a i : ℕ) : ℤ := if i = a then 1 else 0

lemma basis_rel {d : ℕ → ℝ} {a : ℕ} (h : Extra.score d a = 0) : rel d (basis a) := by
  apply sum_eq_zero
  intro x _
  by_cases e : x = a <;> simp [basis,e,h]

def lucky (e : ℕ) (S : Finset ℕ) :=
  e = 85 ∧ S = {60,85,121,143}

def close (S : Finset ℕ) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → linked i j
instance (S : Finset ℕ) : Decidable (close S) := by unfold close; infer_instance
instance (e : ℕ) (S : Finset ℕ) : Decidable (lucky e S) := by unfold lucky; infer_instance

def genuine (i j k l : ℕ) :=
  let S : Finset ℕ := {i,j,k,l}
  (∀ t ∈ S, exam i j k l (basis t) ≠ 0) ∧
  (∀ x ∈ anchor, exam i j k l (probe x) ≠ 0) ∧
  (∀ e ∈ S, close (S.erase e) → lucky e S)

instance (i j k l : ℕ) : Decidable (genuine i j k l) := by unfold genuine; dsimp only; infer_instance

def swept (i j : ℕ) := ∀ t ∈ exits i j,
  t.1 < N ∧ t.2 < N ∧ genuine i j t.1 t.2 ∧ genuine i j t.2 t.1
instance (i j : ℕ) : Decidable (swept i j) := by unfold swept; infer_instance



def audit (i : ℕ) := (List.range N).all fun j =>
  if i < j ∧ linked i j then pass i j (exits i j) && decide (swept i j) else true

def run (a b : ℕ) := (List.range b).all (fun i => audit (a+i))

lemma linked_comm {i j : ℕ} (h : linked i j) : linked j i := by
  unfold linked at *
  rwa [Nat.and_comm]

lemma by_common {x : ℕ} (hx : x ∈ Extra.R i) (hy : x ∈ Extra.R j) : linked i j := by
  have ax : (Extra.rb i).testBit x = true := (Extra.mem.mp hx).2
  have ay : (Extra.rb j).testBit x = true := (Extra.mem.mp hy).2
  intro h
  have z := congrArg (fun a : ℕ => a.testBit x) h
  simp [ax,ay] at z

def solid (A : ℕ → Bool) := ∀ i < N, A i = true

lemma classify {d : ℕ → ℝ} (ok : solid audit)
    (q : Four i j k l) (lt : i < j) (lk : linked i j)
    (key : Extra.score d i ≠ 0 ∨ Extra.score d j ≠ 0) (hs : supp d ⊆ {i,j,k,l}) :
    genuine i j k l := by
  have ho := List.all_eq_true.mp (ok i q.hi) j (List.mem_range.mpr q.hj)
  simp only [lt,lk,and_self,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ho
  have tr : swept i j := ho.2
  have hk := hit q.hi q.hj q.hk q.hl q.ki q.kj q.li q.lj q.kl
    (fun t ht => ⟨(tr t ht).1,(tr t ht).2.1⟩) ho.1 (rank_zero q hs key)
  rcases hk with a|a
  · exact (tr _ a).2.2.1
  exact (tr _ a).2.2.2


/- Every row misses at least two of the three coordinates. -/
set_option maxRecDepth 8192 in
lemma small_row : ∀ a : Fin N,
    (¬ Extra.hit 35 a ∧ ¬ Extra.hit 50 a) ∨ (¬ Extra.hit 35 a ∧ ¬ Extra.hit 99 a) ∨
      (¬ Extra.hit 50 a ∧ ¬ Extra.hit 99 a) := by decide +kernel

lemma missing_probe {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∃ x ∈ anchor, x ∉ Extra.R a ∪ Extra.R b := by
  have s : ∃ x ∈ anchor, ¬ Extra.hit x a ∧ ¬ Extra.hit x b := by
    have aux (p q : ℕ → Prop)
        (u : (p 35 ∧ p 50) ∨ (p 35 ∧ p 99) ∨ (p 50 ∧ p 99))
        (v : (q 35 ∧ q 50) ∨ (q 35 ∧ q 99) ∨ (q 50 ∧ q 99)) :
        ∃ x ∈ anchor, p x ∧ q x := by
      simp [anchor]
      tauto
    exact aux (fun x => ¬ Extra.hit x a) (fun x => ¬ Extra.hit x b)
      (small_row ⟨a,ha⟩) (small_row ⟨b,hb⟩)
  obtain ⟨x,hx,na,nb⟩ := s
  exact ⟨x,hx,fun h => (mem_union.mp h).elim
    (fun w => na (Extra.mem.mp w).2) (fun w => nb (Extra.mem.mp w).2)⟩

lemma all_changed {d : ℕ → ℝ} (q : Four i j k l)
    (key : Extra.score d i ≠ 0 ∨ Extra.score d j ≠ 0)
    (hs : supp d ⊆ {i,j,k,l}) (h : genuine i j k l) :
    supp d = {i,j,k,l} ∧ ∀ x ∈ anchor, d x ≠ 0 := by
  have sub : ({i,j,k,l} : Finset ℕ) ⊆ range N := by
    simp [insert_subset_iff,q.hi,q.hj,q.hk,q.hl]
  refine ⟨Subset.antisymm hs ?_,fun x hx e => h.2.1 x hx
    (exam_zero q hs key (probe_rel _ hx e))⟩
  intro a ha
  exact mem_filter.mpr ⟨sub ha,fun e => h.1 a ha (exam_zero q hs key (basis_rel e))⟩


lemma complete {d : ℕ → ℝ} (ok : solid audit)
    {B : Finset ℕ} (hb : B ⊆ range N) (sz : B.card ≤ 4) (hs : supp d ⊆ B)
    (hi : i ∈ B) (hj : j ∈ B) (lt : i < j) (lk : linked i j)
    (key : Extra.score d i ≠ 0 ∨ Extra.score d j ≠ 0) :
    (supp d).card = 4 ∧ (∀ x ∈ anchor, d x ≠ 0) ∧
    ∀ e ∈ supp d, close ((supp d).erase e) → lucky e (supp d) := by
  obtain ⟨S,bs,st,c⟩ := exists_subsuperset_card_eq hb sz
    (by rw [card_range];decide)
  have hi' := bs hi
  have hj' := mem_erase.mpr ⟨lt.ne',bs hj⟩
  let T := (S.erase i).erase j
  have ct : T.card = 2 := by rw [show T = _ from rfl,card_erase_of_mem hj',card_erase_of_mem hi',c]
  obtain ⟨k,l,kl,et⟩ := card_eq_two.mp ct
  have ek : k ∈ T := by simp [et]
  have el : l ∈ T := by simp [et]
  simp only [T,mem_erase] at ek el
  have eq : S = {i,j,k,l} := by
    rw [← et]
    unfold T
    rw [insert_erase hj',insert_erase hi']
  have q : Four i j k l :=
    ⟨mem_range.mp (hb hi),mem_range.mp (hb hj),mem_range.mp (st ek.2.2),
     mem_range.mp (st el.2.2),lt.ne,ek.2.1,ek.1,el.2.1,el.1,kl⟩
  have sub : supp d ⊆ {i,j,k,l} := eq ▸ (hs.trans bs)
  have h := classify ok q lt lk key sub
  obtain ⟨e,m⟩ := all_changed q key sub h
  rw [e]
  exact ⟨eq ▸ c,m,h.2.2⟩

lemma fill {d : ℕ → ℝ} (ok : solid audit)
    {B : Finset ℕ} (hb : B ⊆ range N) (sz : B.card ≤ 4) (hs : supp d ⊆ B)
    (hi : i ∈ supp d) (hj : j ∈ B) (ne : i ≠ j) (lk : linked i j) :
    (supp d).card = 4 ∧ (∀ x ∈ anchor, d x ≠ 0) ∧
    ∀ e ∈ supp d, close ((supp d).erase e) → lucky e (supp d) := by
  have nz := (mem_filter.mp hi).2
  rcases ne.lt_or_gt with h|h
  · exact complete ok hb sz hs (hs hi) hj h lk (.inl nz)
  exact complete ok hb sz hs hj (hs hi) h (linked_comm lk) (.inr nz)

lemma mate : ∀ i : Fin N, ∃ j ∈ range 28, i.val ≠ j ∧ linked i.val j := by decide +kernel

lemma enough {d : ℕ → ℝ} (ok : solid audit) (h : (supp d).Nonempty) :
    4 ≤ (supp d).card := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,ne,cp⟩ := mate ⟨_,mem_range.mp (mem_filter.mp hi).1⟩
  by_contra! small
  have sub : insert j (supp d) ⊆ range N :=
    insert_subset (mem_range.mpr ((mem_range.mp hj).trans (by decide))) (filter_subset ..)
  have count := fill ok sub ((card_insert_le _ _).trans (show (supp d).card+1 ≤ 4 by omega))
    (subset_insert _ _) hi (mem_insert_self ..) ne cp
  omega


section
open Extra (Half R score)
variable {m d : ℕ → ℝ} {e : ℕ}

set_option maxRecDepth 4096 in
structure Collision (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ JRSeven.D, 0 ≤ m x
  live : ∀ x ∈ JRSeven.D, d x ≠ 0 → 0 < m x
  pos : 0 < ∑ x ∈ JRSeven.D, m x
  half : ∀ i ∈ (supp d).erase e, Half m (R i)

lemma Collision.touch (c : Collision e m d)
    (hi : i ∈ (supp d).erase e) (hj : j ∈ (supp d).erase e)
    (hx : ∀ x ∈ anchor, d x ≠ 0) : linked i j := by
  by_contra ne
  have u : Disjoint (R i) (R j) := disjoint_left.mpr fun _ s t => ne (by_common s t)
  have si := mem_range.mp (mem_filter.mp (mem_of_mem_erase hi)).1
  have sj := mem_range.mp (mem_filter.mp (mem_of_mem_erase hj)).1
  obtain ⟨x,hx',n⟩ := missing_probe si sj
  have xd : x ∈ JRSeven.D := (by decide : anchor ⊆ JRSeven.D) hx'
  have hp := c.live x xd (hx x hx')
  have sub := insert_subset xd (union_subset (Extra.inside i) (Extra.inside j))
  have h := sum_le_sum_of_subset_of_nonneg (f:=m) sub (fun t ht _ => c.nn t ht)
  rw [sum_insert n,sum_union u] at h
  have a := c.half i hi
  have b := c.half j hj
  unfold Half at *
  linarith

set_option maxRecDepth 8192 in
lemma Collision.intersect (c : Collision e m d)
    (size : ((supp d).erase e).card = 3) :
    ∃ i ∈ (supp d).erase e, ∃ j ∈ (supp d).erase e, i ≠ j ∧ linked i j := by
  by_contra! bad
  obtain ⟨a,b,t,ab,at',bt,h⟩ := card_eq_three.mp size
  have ha : a ∈ (supp d).erase e := by simp [h]
  have hb : b ∈ (supp d).erase e := by simp [h]
  have ht : t ∈ (supp d).erase e := by simp [h]
  have ds {x y} (hx : x ∈ (supp d).erase e) (hy : y ∈ (supp d).erase e) (ne : x ≠ y) :
      Disjoint (R x) (R y) :=
    disjoint_left.mpr fun _ u v => bad x hx y hy ne (by_common u v)
  have sub := union_subset (union_subset (Extra.inside a) (Extra.inside b)) (Extra.inside t)
  have l := sum_le_sum_of_subset_of_nonneg (f:=m) sub (fun x hx _ => c.nn x hx)
  rw [sum_union (disjoint_union_left.mpr ⟨ds ha ht at',ds hb ht bt⟩),sum_union (ds ha hb ab)] at l
  have aa := c.half a ha
  have bb := c.half b hb
  have tt := c.half t ht
  unfold Half at *
  linarith only [aa,bb,tt,l,c.pos]

theorem winner (ok : solid audit) (c : Collision e m d) (ne : (supp d).Nonempty)
    (small : ((supp d).erase e).card ≤ 3) : lucky e (supp d) := by
  have low := enough ok ne
  have he : e ∈ supp d := by
    by_contra n
    rw [erase_eq_of_notMem n] at small
    omega
  have ct := card_erase_of_mem he
  obtain ⟨a,ha,b,hb,ab,l⟩ := c.intersect (by omega)
  have ha' := mem_of_mem_erase ha
  have hb' := mem_of_mem_erase hb
  have sub : supp d ⊆ range N := filter_subset ..
  obtain ⟨_,hx,all⟩ := fill ok sub (by omega) Subset.rfl ha' hb' ab l
  exact all e he (fun _ hi _ hj _ => c.touch hi hj hx)

end


def patched (i : ℕ) :=
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  if i = 175 then ({76, 85, 88, 91, 105, 109} : Finset ℕ) else
  JRSeven.row i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma changed : ∀ i ∈ range N,
    JRSeven.ok.testBit i = true ∧ patched i = JRSeven.row i ∨
      patched i = Extra.R i := by
  have h : ∀ i ∈ range N, JRSeven.ok.testBit i = true ∨
      i ∈ ({28,29,30,31,33,35,52,75,78} : Finset ℕ) := by decide +kernel
  intro i hi
  by_cases m : i ∈ ({28,29,30,31,33,35,52,75,78} : Finset ℕ)
  · exact .inr ((by decide +kernel : ∀ j ∈ ({28,29,30,31,33,35,52,75,78} : Finset ℕ),
        patched j = Extra.R j) i m)
  refine .inl ⟨(h i hi).resolve_right m,?_⟩
  simp only [mem_insert,mem_singleton,not_or] at m
  have lt : i < 175 := mem_range.mp hi
  unfold patched
  split_ifs <;> first | rfl | omega

lemma match_row (hi : i ∈ range N) : patched i = Extra.R i := by
  rcases changed i hi with ⟨ho,m⟩|m
  · exact m.trans (Extra.old_eq hi ho).symm
  exact m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma row_data : ((range N).image Extra.rb).card = (range N).card ∧
    ∀ i ∈ range N, Extra.rb i < 2^171 := by decide +kernel

lemma distinct (hi : i ∈ range N) (hj : j ∈ range N) (eq : Extra.R i = Extra.R j) :
    i = j := by
  apply injOn_of_card_image_eq row_data.1 hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases h : x ∈ JRSeven.D
  · apply Bool.eq_iff_iff.mpr
    change Extra.hit x i ↔ Extra.hit x j
    have u : x ∈ Extra.R i ↔ x ∈ Extra.R j := eq ▸ Iff.rfl
    simpa only [Extra.mem,h,true_and] using u
  · have m : 2^171 ≤ (2:ℕ)^x := Nat.pow_le_pow_right (by decide) (by
      simpa [JRSeven.D] using h)
    rw [Nat.testBit_eq_false_of_lt ((row_data.2 i hi).trans_le m),
      Nat.testBit_eq_false_of_lt ((row_data.2 j hj).trans_le m)]


open Extra (R score)

lemma distinguish {d : ℕ → ℝ} (h : ¬ ∀ x ∈ JRSeven.D, d x = 0) :
    (supp d).Nonempty := by
  by_contra n
  have hz {i} (hi : i ∈ range N) : score d i = 0 :=
    by_contra fun z => n ⟨i,mem_filter.mpr ⟨hi,z⟩⟩
  have z := Extra.annihilate d 4
  change ∑ i ∈ range (175+1), (Extra.vec i 4:ℝ)*score d i = 0 at z
  rw [sum_range_succ,sum_eq_zero (s:=range 175) (f:=fun i => (Extra.vec i 4:ℝ)*score d i)
    (fun i hi => mul_eq_zero_of_right _ (hz hi)),zero_add] at z
  have e : score d 175 = 0 := (mul_eq_zero.mp z).resolve_left (by
    exact_mod_cast (by decide +kernel : Extra.vec 175 4 ≠ 0))
  apply h
  apply Extra.from_zero
  intro i hi
  have hh : i < 176 := mem_range.mp hi
  by_cases a : i = 175
  · exact a.symm ▸ e
  exact hz (mem_range.mpr (show i < 175 by omega))

lemma score_sub (w v : ℕ → ℝ) (i : ℕ) : score (w-v) i = score w i - score v i := by
  simp only [Extra.score,Pi.sub_apply,sum_sub_distrib]
  ring

lemma score_add (w v : ℕ → ℝ) (i : ℕ) : score (w+v) i = score w i + score v i := by
  simp only [Extra.score, Pi.add_apply, sum_add_distrib]
  ring

set_option maxRecDepth 8192 in
lemma collision {e : ℕ} {w v : ℕ → ℝ} (hw : ∀ x ∈ JRSeven.D, 0 ≤ w x)
    (hv : ∀ x ∈ JRSeven.D, 0 ≤ v x) (ne : ¬ ∀ x ∈ JRSeven.D, w x = v x)
    (ha : ∀ i ∈ range N, i ≠ e → score w i ^ 2 = score v i ^ 2) :
    Collision e (w+v) (w-v) := by
  have nn : ∀ x ∈ JRSeven.D, 0 ≤ (w+v) x := fun x hx => add_nonneg (hw x hx) (hv x hx)
  have live : ∀ x ∈ JRSeven.D, (w-v) x ≠ 0 → 0 < (w+v) x := by
    intro x hx h
    simp only [Pi.sub_apply] at h
    change 0 < w x + v x
    by_contra! n
    exact h (by linarith [hw x hx,hv x hx])
  refine ⟨nn, live, ?_, ?_⟩
  · push Not at ne
    obtain ⟨x,hx,hd⟩ := ne
    exact sum_pos' nn ⟨x,hx,live x hx (sub_ne_zero.mpr hd)⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₂
  have eq := ha i h₃ h₁
  have z : score (w+v) i = 0 := by
    have zero : score (w-v) i * score (w+v) i = 0 := by
      rw [score_add,score_sub]
      linear_combination eq
    exact (mul_eq_zero.mp zero).resolve_left h₄
  exact (sub_eq_zero.mp z).symm

def Segment (lo hi : ℕ) := ∀ t, lo ≤ t → t < hi → audit t = true

lemma begin_check (lo : ℕ) : Segment lo lo := fun _ h h' => (Nat.not_lt.mpr h h').elim

lemma cover_next {lo a b : ℕ} (start : Segment lo a) (t : run a b = true) :
    Segment lo (a+b) := by
  intro i low hi
  by_cases h : i < a
  · exact start i low h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  exact List.all_eq_true.mp t r (List.mem_range.mpr (by omega))

end PrefixRank
