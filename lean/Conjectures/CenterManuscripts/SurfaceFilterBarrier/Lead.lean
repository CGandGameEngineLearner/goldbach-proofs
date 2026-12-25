import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Compare

namespace SFB
noncomputable section

abbrev Mono := ℕ × ℕ × ℕ
abbrev Term := ℤ × Mono
abbrev Poly := List Term
def total (f : Mono → ℤ) (p : Poly) : ℤ := (p.map fun u => u.1*f u.2).sum

def same (x y : ℤ) := (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

lemma top_est {m n : ℕ} {M : ℤ} (hm : 0 < M) (hn : n < m) (p : Poly)
    (f : Mono → ℤ) (hl : p.length = n) (h : ∀ u ∈ p, |u.1*f u.2| *m < M) :
    |total f p| < M := by
  have h1 (q : Poly) (hh : ∀ u ∈ q, |u.1*f u.2| *m < M) :
      |total f q| *m ≤ q.length*M := by
    induction q with
    | nil => simp [total]
    | cons u q ih =>
      have h2 := ih fun v hv => hh v (List.mem_cons_of_mem _ hv)
      have h3 := hh u List.mem_cons_self
      rw [show total f (u::q) = u.1*f u.2 + total f q by simp [total],List.length_cons]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (abs_add_le (u.1*f u.2) (total f q)) (Int.natCast_nonneg m)]
  have hh := h1 p h
  have : (p.length:ℤ) < m := by omega
  nlinarith

lemma split_sum (p : Poly) (a : Mono) (f : Mono → ℤ) :
    total f p = (p.map (fun v => if v.2=a then v.1 else 0)).sum * f a +
      total f (p.filter (fun v => decide (v.2 ≠ a))) := by
  induction p with
  | nil => simp [total]
  | cons u p ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    by_cases he : u.2=a <;> simp [he, ih] <;> ring

lemma head_sign {a x y u v : ℤ} (ha : a ≠ 0) (hx : |u| < x) (hy : |v| < y) :
    same (a*x+u) (a*y+v) := by
  unfold same
  rcases lt_or_gt_of_ne ha with h|h
  · have hh : a ≤ -1 := by omega
    have h1 : a*x ≤ -x := by nlinarith [abs_nonneg u]
    have h2 : a*y ≤ -y := by nlinarith [abs_nonneg v]
    simp only [abs_lt] at hx hy
    omega
  · have hh : 1 ≤ a := by omega
    have h1 : x ≤ a*x := by nlinarith [abs_nonneg u]
    have h2 : y ≤ a*y := by nlinarith [abs_nonneg v]
    simp only [abs_lt] at hx hy
    omega

lemma lead {m : ℕ} {f g : Mono → ℤ} (p : Poly) (hl : p.length ≤ m)
    (hs : ∀ u ∈ p, |u.1| = 1)
    (hp : ∀ u ∈ p, 0 < f u.2 ∧ 0 < g u.2)
    (hc : ∀ u ∈ p, ∀ v ∈ p, u.2 ≠ v.2 → Apart m m (f u.2) (f v.2) (g u.2) (g v.2)) :
    same (total f p) (total g p) := by
  classical
  by_cases he : p = []
  · simp [he,total,same]
  have hne : p.toFinset.Nonempty := by simpa using he
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image p.toFinset (fun v => f v.2) hne
  rw [List.mem_toFinset] at hu
  let q := p.filter (fun v => decide (v.2 ≠ u.2))
  have hq : q.length < p.length := List.length_filter_lt_length_iff_exists.mpr ⟨u,hu,by simp⟩
  have hq' {v} (hv : v ∈ q) := (List.mem_filter.mp hv).1
  rw [split_sum p u.2 f,split_sum p u.2 g]
  by_cases h0 : (p.map (fun v => if v.2=u.2 then v.1 else 0)).sum = 0
  · rw [h0,zero_mul,zero_add,zero_mul,zero_add]
    exact lead q (by omega) (fun v h => hs v (hq' h)) (fun v h => hp v (hq' h))
      (fun v h w h' => hc v (hq' h) w (hq' h'))
  have small (v) (hv : v ∈ q) :
      |v.1*f v.2| *m < f u.2 ∧ |v.1*g v.2| *m < g u.2 := by
    have hv' := hq' hv
    have hvp := hp v hv'
    rw [abs_mul,abs_mul,hs v hv',one_mul,one_mul,abs_of_pos hvp.1,abs_of_pos hvp.2]
    rcases hc v hv' u hu (of_decide_eq_true (List.mem_filter.mp hv).2) with h|h
    · exact h
    have hm : (1:ℤ) ≤ m := by omega
    have hmax' := hmax v (List.mem_toFinset.mpr hv')
    exact (h.1.not_ge (hmax'.trans (le_mul_of_one_le_right (hp u hu).1.le hm))).elim
  exact head_sign h0 (top_est (hp u hu).1 (hq.trans_le hl) q f rfl fun v h => (small v h).1)
    (top_est (hp u hu).2 (hq.trans_le hl) q g rfl fun v h => (small v h).2)
termination_by p.length
decreasing_by exact hq

end
end SFB
