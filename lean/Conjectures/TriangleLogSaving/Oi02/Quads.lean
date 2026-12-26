import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Sets

/- Scan4 -/

namespace Orchard
namespace Square
open Finset
def pivots : List (ℕ × ℕ × ℕ) := [(1,147,170),(128,140,160),(95,131,143),(129,142,158),(123,149,174),(131,136,160),(124,151,167),(134,135,174),(89,122,150),(125,148,172),(120,135,156),(122,143,164),(21,127,146),(119,151,174),(124,141,163),(118,147,163),(123,138,166),(1,75,152),(132,144,162),(133,146,156),(133,152,163),(126,147,157),(134,148,159),(116,148,162),(131,154,171),(83,120,141),(107,134,167),(130,153,172),(61,151,160),(133,140,165),(1,139,162),(81,133,170),(59,128,152),(115,118,158),(116,143,155),(123,144,157),(105,117,159),(117,153,168),(93,126,136),(91,125,154),(55,134,142),(113,126,164),(128,139,171),(129,153,162),(119,142,161),(87,117,145),(19,127,150),(116,150,166),(57,116,136),(43,130,147),(122,145,165),(53,119,146),(127,144,167),(79,117,140),(85,126,151),(22,119,138),(77,125,135),(120,149,164),(130,138,164),(99,132,137),(97,118,139),(35,129,137),(69,132,166),(1,111,155),(94,142,166),(45,133,139),(67,120,167),(114,145,155),(65,126,165),(41,118,144),(51,130,141),(73,116,171),(106,137,168),(39,122,172),(112,145,160),(63,127,159),(88,151,155),(33,127,138),(86,119,157),(84,125,161),(21,109,152),(31,123,153),(49,128,149),(21,78,120),(82,117,170),(80,130,155),(21,71,132),(68,135,165),(98,139,169),(104,137,157),(21,54,140),(17,131,168),(101,150,170),(76,128,168),(92,139,159),(74,123,160),(29,129,145),(90,153,156),(52,147,167),(46,152,157),(36,118,169),(96,138,158),(64,148,169),(27,124,137),(72,141,174),(60,135,163),(34,125,166),(66,146,168),(40,119,165),(110,154,159),(38,124,156),(108,143,170),(102,136,167),(58,154,164),(44,137,172),(32,129,169),(56,138,170),(50,144,171),(48,146,161),(21,100,136),(42,132,158),(19,106,107),(24,68,69),(28,128,156),(11,94,95),(62,149,158),(11,124,171),(2,82,83),(70,142,172),(9,88,89),(0,74,75),(19,104,105),(21,114,115),(26,122,159),(22,60,61),(1,78,79),(12,98,99),(12,96,97),(2,80,81),(17,58,59),(15,54,55),(1,76,77),(21,112,113),(10,92,93),(23,64,65),(3,86,87),(3,84,85),(15,52,53),(6,22,36),(16,56,57),(20,110,111),(8,42,43),(20,108,109),(6,34,35),(7,40,41),(25,72,73),(24,66,67),(23,62,63),(17,18,102),(25,70,71),(18,100,101),(4,28,29),(10,90,91),(7,38,39),(13,19,46),(13,44,45),(5,32,33),(4,26,27),(14,50,51),(5,11,31),(14,48,49)]
def picks (x : ℕ) := pivots[x]?.getD (0,0,0)
def a (x : ℕ) := (picks x).1
def b (x : ℕ) := (picks x).2.1
def c (x : ℕ) := (picks x).2.2
def has (i x : ℕ) : Bool := (col2 x).testBit i
def realRow (i : ℕ) := (List.range 171).all fun z => (rowCode i).testBit z == has i z
def valid (x : ℕ) := decide (
    a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x ∧ has (a x) x ∧ has (b x) x ∧ has (c x) x ∧
    realRow (a x) ∧ realRow (b x) ∧ realRow (c x) ∧
    rowCode (a x) &&& rowCode (b x) = 2^x ∧ rowCode (a x) &&& rowCode (c x) = 2^x ∧
    rowCode (b x) &&& rowCode (c x) = 2^x)
def touches (x y : ℕ) := has (a x) y || has (b x) y || has (c x) y
def selectRow (i y : ℕ) := if has i y then 0 else rowCode i
def near (x y : ℕ) := selectRow (a x) y ||| selectRow (b x) y ||| selectRow (c x) y
def hits (x y z : ℕ) := (near x y).testBit z
def gate (x y : ℕ) := if touches x y || touches y x then near x y &&& near y x else 0

def winners : List ((ℕ × ℕ) × ℕ × ℕ) := [((26,158),(22,112)),((55,149),(78,116)),((81,169),(4,27)),((81,169),(4,97)),((100,148),(69,88)),((100,148),(69,102)),((100,148),(69,115)),((100,148),(69,150)),((112,158),(5,26)),((112,158),(10,26)),((112,158),(26,38)),((112,158),(26,48)),((112,158),(26,89)),((112,158),(26,94)),((112,158),(26,101)),((112,158),(26,119))]
def pass (x y z t : ℕ) :=
  decide (x < y ∧ z < t ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ mismatch x y z t)
def record (x y z t : ℕ) := decide (pass x y z t → ((x,y),(z,t)) ∈ winners)
def scan (x y : ℕ) :=
  let g := gate x y
  (g == 0) || (List.range 171).all fun z =>
    !g.testBit z || (List.range 171).all fun t =>
      !(hits x y t || hits y x t) || (record x y z t && record x y t z)
def run (y : ℕ) := (List.range y).all fun x => scan x y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem good : (List.range 171).all valid := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem complete : (List.range 171).all run := by decide +kernel

end Square
end Orchard

/- Proof4 -/

namespace Orchard
open Finset
namespace Square

variable {x y z t i j : ℕ}

def rest (x y z t : ℕ) :=
  let p := col2 x ^^^ col2 y
  p ^^^ (p &&& (col2 z ^^^ col2 t))
def miss (x y z t i : ℕ) := has i x ∧ ¬ has i y ∧ ¬ has i z ∧ ¬ has i t

theorem marked (h : miss x y z t i) : (rest x y z t).testBit i := by
  simp only [miss,has] at h
  obtain ⟨a,b,c,d⟩ := h
  simp [rest,Nat.testBit_xor,Nat.testBit_and,a,b,c,d]

theorem mirror (x y z t : ℕ) : rest x y z t = rest y x z t := by
  unfold rest
  rw [Nat.xor_comm (col2 x) (col2 y)]

theorem real_at (hr : realRow i) (hz : z ∈ D) : (rowCode i).testBit z = has i z :=
  (beq_iff_eq.mp (List.all_eq_true.mp hr z (List.mem_range.mpr (mem_range.mp hz))))

theorem checked (hx : x ∈ D) :
    a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x ∧ has (a x) x ∧ has (b x) x ∧ has (c x) x ∧
    realRow (a x) ∧ realRow (b x) ∧ realRow (c x) ∧
    rowCode (a x) &&& rowCode (b x) = 2^x ∧ rowCode (a x) &&& rowCode (c x) = 2^x ∧
    rowCode (b x) &&& rowCode (c x) = 2^x :=
  of_decide_eq_true (List.all_eq_true.mp good x (List.mem_range.mpr (mem_range.mp hx)))

theorem exclusive (hx : x ∈ D) (hz : z ∈ D) (n : x ≠ z) :
    ¬ (has (a x) z ∧ has (b x) z) ∧ ¬ (has (a x) z ∧ has (c x) z) ∧
    ¬ (has (b x) z ∧ has (c x) z) := by
  obtain ⟨_,_,_,_,_,_,p,q,r,u,v,w⟩ := checked hx
  have aux {i j : ℕ} (hi : realRow i) (hj : realRow j)
      (e : rowCode i &&& rowCode j = 2^x) : ¬ (has i z ∧ has j z) := by
    have h := congrArg (fun m => Nat.testBit m z) e
    simp only [Nat.testBit_and,Nat.testBit_two_pow,real_at hi hz,real_at hj hz,decide_eq_false n] at h
    intro s
    simp [s.1,s.2] at h
  exact ⟨aux p q u,aux p r v,aux q r w⟩

theorem ray (hx : x ∈ D) (hz : z ∈ D) (y : ℕ) :
    hits x y z ↔ ((¬ has (a x) y ∧ has (a x) z) ∨ (¬ has (b x) y ∧ has (b x) z)) ∨
      (¬ has (c x) y ∧ has (c x) z) := by
  obtain ⟨_,_,_,_,_,_,p,q,r,_⟩ := checked hx
  have aux {i : ℕ} (hi : realRow i) : (selectRow i y).testBit z = true ↔ ¬ has i y ∧ has i z := by
    unfold selectRow
    by_cases h : has i y <;> simp [h,real_at hi hz]
  simp only [hits,near,Nat.testBit_or,Bool.or_eq_true,aux p,aux q,aux r]

theorem side (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t)
    (sp : sparse2 (rest x y z t)) :
    (hits x y z ∨ hits x y t) ∧
      ((∃ i, miss x y z t i) ∨ (touches x y ∧ hits x y z ∧ hits x y t)) := by
  obtain ⟨ab,ac,bc,ha,hb,hc,_⟩ := checked hx
  have ey := exclusive hx hy xy
  have ez := exclusive hx hz xz
  have et := exclusive hx ht xt
  have pair {i j : ℕ} (n : i ≠ j) (a : has i x) (b : has j x) :
      ¬ (¬ has i y ∧ ¬ has i z ∧ ¬ has i t) ∨ ¬ (¬ has j y ∧ ¬ has j z ∧ ¬ has j t) :=
    or_iff_not_imp_right.mpr fun q p => n
      (sparse_unique sp i j (marked ⟨a,p⟩) (marked ⟨b,not_not.mp q⟩))
  have u := pair ab ha hb
  have v := pair ac ha hc
  have w := pair bc hb hc
  simp only [ray hx hz,ray hx ht,touches,Bool.or_eq_true]
  constructor
  · grind (splits := 20)
  by_cases e : ∃ i, miss x y z t i
  · exact .inl e
  right
  have k {i : ℕ} (a : has i x) : has i y ∨ has i z ∨ has i t := by
    by_contra! n
    exact e ⟨i,a,n⟩
  have u' := k ha
  have v' := k hb
  have w' := k hc
  grind (splits := 20)

theorem detect (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (ok : pass x y z t) :
    ((gate x y).testBit z ∧ (hits x y t ∨ hits y x t)) ∨
    ((gate x y).testBit t ∧ (hits x y z ∨ hits y x z)) := by
  simp only [pass,decide_eq_true_eq] at ok
  obtain ⟨xy,_,xz,xt,yz,yt,m⟩ := ok
  have p : sparse2 (rest x y z t) := by simpa only [rest,mismatch,ite_eq_right xz] using m
  have q : sparse2 (rest y x z t) := by rw [mirror]; exact p
  obtain ⟨u,v⟩ := side hx hy hz ht xy.ne xz xt p
  obtain ⟨w,r⟩ := side hy hx hz ht xy.ne' yz yt q
  have d : (touches x y ∧ hits x y z ∧ hits x y t) ∨
      (touches y x ∧ hits y x z ∧ hits y x t) := by
    rcases v with ⟨i,hi⟩|h
    · rcases r with ⟨j,hj⟩|h
      · have h2 := marked hj
        rw [mirror] at h2
        have ij := sparse_unique p i j (marked hi) h2
        exact False.elim (hi.2.1 (ij.symm ▸ hj.1))
      · exact .inr h
    · exact .inl h
  have g : touches x y || touches y x := by
    simpa only [Bool.or_eq_true] using d.imp And.left And.left
  simp only [gate,ite_eq_left g,Nat.testBit_and,Bool.and_eq_true]
  rcases d with d|d
  · rcases w with w|w
    · exact .inl ⟨⟨d.2.1,w⟩,.inl d.2.2⟩
    · exact .inr ⟨⟨d.2.2,w⟩,.inl d.2.1⟩
  · rcases u with u|u
    · exact .inl ⟨⟨u,d.2.1⟩,.inr d.2.2⟩
    · exact .inr ⟨⟨u,d.2.2⟩,.inr d.2.1⟩

theorem scanned (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D) (xy : x < y)
    (g : (gate x y).testBit z) (h : hits x y t ∨ hits y x t) :
    record x y z t ∧ record x y t z := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp complete y
    (List.mem_range.mpr (mem_range.mp hy))) x (List.mem_range.mpr xy)
  have n : gate x y ≠ 0 := by intro e; simp [e] at g
  simp only [scan,Bool.or_eq_true,beq_iff_eq,n,false_or,List.all_eq_true] at h1
  have h2 := h1 z (List.mem_range.mpr (mem_range.mp hz))
  have h3 := (h2.resolve_left (by simp [g])) t (List.mem_range.mpr (mem_range.mp ht))
  have q : hits x y t || hits y x t := by simpa only [Bool.or_eq_true] using h
  simpa only [Bool.and_eq_true] using h3.resolve_left (by simp [q])

theorem accept (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (ok : pass x y z t) : ((x,y),(z,t)) ∈ winners := by
  have xy : x < y := (of_decide_eq_true ok).1
  rcases detect hx hy hz ht ok with ⟨g,h⟩|⟨g,h⟩
  · exact of_decide_eq_true (scanned hy hz ht xy g h).1 ok
  · exact of_decide_eq_true (scanned hy ht hz xy g h).2 ok

def verified (e : (ℕ × ℕ) × ℕ × ℕ) := decide (
  e.1.1 < 171 ∧ e.1.2 < 171 ∧ e.2.1 < 171 ∧ e.2.2 < 171 ∧ pass e.1.1 e.1.2 e.2.1 e.2.2)

set_option maxRecDepth 4096 in
theorem included : winners.all verified := by decide +kernel

theorem result (x y z t : ℕ) : verified ((x,y),(z,t)) ↔ ((x,y),(z,t)) ∈ winners := by
  constructor
  · intro v
    simp only [verified,decide_eq_true_eq] at v
    obtain ⟨p,q,r,s,h⟩ := v
    exact accept (mem_range.mpr p) (mem_range.mpr q) (mem_range.mpr r) (mem_range.mpr s) h
  · exact List.all_eq_true.mp included _

end Square

set_option maxRecDepth 8192 in
open Orchard.Square in
theorem four_count (hc : ∀ {x y z t : ℕ}, x ∈ D → y ∈ D → z ∈ D → t ∈ D →
    (fails x y z t ↔ mismatch x y z t = true)) : F.card = 16 := by
  classical
  have listed : F = winners.toFinset := by
    apply Finset.ext
    rintro ⟨⟨x,y⟩,z,t⟩
    simp only [F,mem_filter,mem_product,List.mem_toFinset,← result,verified,
      Orchard.Square.pass,decide_eq_true_eq,D,mem_range]
    constructor
    · rintro ⟨⟨⟨p,q⟩,r,s⟩,xl,zl,xz,xt,yz,yt,f⟩
      exact ⟨p,q,r,s,xl,zl,xz,xt,yz,yt,(hc (mem_range.mpr p) (mem_range.mpr q)
        (mem_range.mpr r) (mem_range.mpr s)).mp f⟩
    · rintro ⟨p,q,r,s,xl,zl,xz,xt,yz,yt,m⟩
      exact ⟨⟨⟨p,q⟩,r,s⟩,xl,zl,xz,xt,yz,yt,(hc (mem_range.mpr p) (mem_range.mpr q)
        (mem_range.mpr r) (mem_range.mpr s)).mpr m⟩
  rw [listed]
  decide +kernel

end Orchard
