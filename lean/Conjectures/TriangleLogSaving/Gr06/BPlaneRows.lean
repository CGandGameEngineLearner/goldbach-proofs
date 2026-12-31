import Conjectures.TriangleLogSaving.Gr06.BPlaneCRT
import Conjectures.TriangleLogSaving.Gr06.BBridge

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 PlaneRows with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV.PlaneAux
open Crown

def step (d x i : ℕ) := x+d*i

def row (N T d x : ℕ) := (range (N/d+1)).filter fun i => step d x i < T

private lemma remStep {d x : ℕ} (hx : x < d) (i : ℕ) :
    step d x i % d = x := by simp [step, Nat.mod_eq_of_lt hx]

lemma sumRow {N T : ℕ} (ht : T ≤ N) (R : Finset (ℤ × ℤ × ℤ)) (s : Finset ℕ)
    (hd : 0 < qr s) (u : ℕ × ℕ) (hu : u.1 < qr s ∧ u.2 < qr s ∧ ∀ p ∈ s, hit R u p)
    (F : ℕ × ℕ → ℝ) :
    let J := (range T ×ˢ range T).filter fun z => ∀ p ∈ s, hit R z p
    (∑ z ∈ J.filter (fun z => remPair (qr s) z = u), F z) =
      ∑ i ∈ row N T (qr s) u.1, ∑ j ∈ row N T (qr s) u.2,
        F (step (qr s) u.1 i, step (qr s) u.2 j) := by
  let d := qr s
  have dec (z x : ℕ) (h : z % d = x) : step d x (z/d) = z := by
    rw [step,← h,Nat.mod_add_div]
  have mem (z x : ℕ) (hz : z ∈ range T) (h : z % d = x) : z/d ∈ row N T d x := by
    have he := mem_range.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (he.le.trans ht))),
      by rw [dec z x h]; exact he⟩
  have div (x : ℕ) (hx : x < d) (i : ℕ) : step d x i / d = i := by
    rw [step,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hx,zero_add]
  dsimp only
  rw [← sum_product']
  refine sum_bij' (fun z _ => (z.1 / d,z.2 / d))
    (fun ij _ => (step d u.1 ij.1,step d u.2 ij.2)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hm,e⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hm).1
    exact mem_product.mpr ⟨mem _ _ h1 (congrArg Prod.fst e),mem _ _ h2 (congrArg Prod.snd e)⟩
  · intro ij hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have e : remPair (qr s) (step d u.1 ij.1,step d u.2 ij.2) = u :=
      Prod.ext (remStep hu.1 _) (remStep hu.2.1 _)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (mem_filter.mp hi).2,mem_range.mpr (mem_filter.mp hj).2⟩,?_⟩,e⟩
    intro p hp
    rw [← reduceHit hp,e]
    exact hu.2.2 p hp
  · intro z hz
    have e := (mem_filter.mp hz).2
    exact Prod.ext (dec _ _ (congrArg Prod.fst e)) (dec _ _ (congrArg Prod.snd e))
  · intro ij _
    exact Prod.ext (div _ hu.1 _) (div _ hu.2.1 _)
  intro z hz
  have e := (mem_filter.mp hz).2
  exact congrArg F (Prod.ext (dec _ _ (congrArg Prod.fst e)) (dec _ _ (congrArg Prod.snd e))).symm

private lemma point {N k z : ℕ} (h : Bank N k) (hz : z ∈ Icc (8*N) (15*N)) :
    |delta N z| ≤ 20*level N := by
  have hn := h.np
  obtain ⟨hl,hu⟩ := mem_Icc.mp hz
  have ht : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hl' := log_nonneg ht
  have hu' : log z ≤ log 15 + level N := by
    rw [level,← Real.log_mul (by norm_num) (by positivity)]
    exact log_le_log (by linarith) (by exact_mod_cast hu)
  have hm := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<15)
  have hc := h.price
  have hg := h.lg
  unfold delta rough pw
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

def term (N : ℕ) (a b c : ℤ) (f g : ℕ → ℝ) (z : ℕ × ℕ) :=
  delta N (c+a*z.1+b*z.2).toNat * f z.1 * g z.2

lemma fiber {N k T d : ℕ} (h : Bank N k) (hd : 0 < d) (hd' : d ≤ N)
    (bound : ∀ (b : ℤ) (α : ℝ), ‖∑ z ∈ strip (8*N) (15*N) d b, (delta N z:ℂ)*wave α z‖ ≤
      (N:ℝ) / d / (level N)^2000)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (haa : |a| ≤ 20) (hbb : |b| ≤ 20)
    (hz : ∀ i ∈ range T, ∀ j ∈ range T, c + a*i+b*j ∈ Set.Icc (8*(N:ℤ)) (15*N))
    (f g : ℕ → ℝ) (hf : ∀ i ∈ range T, |f i| ≤ 1) (hg : ∀ j ∈ range T, |g j| ≤ 1)
    (x y : ℕ) :
    let F := fun i j => term N a b c f g (step d x i,step d y j)
    |∑ i ∈ row N T d x, ∑ j ∈ row N T d y, F i j| ≤
      10*(N:ℝ)^2/(level N)^2000/d^2 ∧
    (∑ i ∈ row N T d x, ∑ j ∈ row N T d y, |F i j|) ≤ 200*(N:ℝ)^2*level N/d^2 := by
  have hl := h.lp
  have mem (r i : ℕ) (hi : i ∈ row N T d r) := mem_range.mpr (mem_filter.mp hi).2
  have lim (r i : ℕ) (hi : i ∈ row N T d r) := mem_range.mp (mem_filter.mp hi).1
  have eq (i j : ℕ) : c+a*step d x i+b*step d y j =
      c+a*x+b*y+(d:ℤ)*(a*i+b*j) := by unfold step; push_cast; ring
  dsimp only
  constructor
  · have e := bridge h.np hd hd' _ (by positivity : 0 ≤ (N:ℝ)/d/(level N)^2000)
      bound a b (c+a*x+b*y) ha hb haa hbb _ _ (lim x) (lim y)
      (fun i hi j hj => by rw [← eq]; exact hz _ (mem x i hi) _ (mem y j hj))
      (fun i => f (step d x i)) (fun j => g (step d y j))
      (fun i hi => hf _ (mem x i hi)) (fun j hj => hg _ (mem y j hj))
    simp only [term,eq]
    exact e.trans_eq (by field_simp)
  have count (r : ℕ) : ((row N T d r).card:ℝ) ≤ 2*N/d := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := card_filter_le (range (N/d+1)) (fun i => step d r i < T)
    rw [card_range] at h1
    have h2 := Nat.mul_le_mul_right d h1
    rw [Nat.add_mul,one_mul] at h2
    have h3 := Nat.div_mul_le_self N d
    exact_mod_cast (show (row N T d r).card*d ≤ 2*N by unfold row; omega)
  calc
    _ ≤ ∑ _i ∈ row N T d x, ∑ _j ∈ row N T d y, 20*level N := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      obtain ⟨h1,h2⟩ := hz _ (mem x i hi) _ (mem y j hj)
      simp only [term,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (hg _ (mem y j hj))).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (hf _ (mem x i hi))).trans
          (point h (mem_Icc.mpr ⟨by omega,by omega⟩)))
    _ ≤ (2*(N:ℝ)/d)*(2*N/d*(20*level N)) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul (count x) (mul_le_mul_of_nonneg_right (count y) (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg (N:ℝ)]

end EngineV.PlaneAux
