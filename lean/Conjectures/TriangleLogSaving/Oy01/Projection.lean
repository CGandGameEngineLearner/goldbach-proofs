import Conjectures.TriangleLogSaving.Oy01.AuxGeom
import Conjectures.TriangleLogSaving.Ou02.Weights
import Conjectures.TriangleLogSaving.Os04.Finish
namespace OY1.PosCheck
open Finset PairErasure OWaux
open OU02 (value coef)
open scoped Classical

def minor3 (i j k : ℕ) (f g h : ℕ → ℤ) :=
  (f j * g k - f k * g j) * h i +
  (f k * g i - f i * g k) * h j +
  (f i * g j - f j * g i) * h k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma minorZero {i j k : ℕ} {x y w : ℝ} (hx : x ≠ 0)
    (f g h : ℕ → ℤ)
    (hf : (f i : ℝ) * x + f j * y + f k * w = 0)
    (hg : (g i : ℝ) * x + g j * y + g k * w = 0)
    (hh : (h i : ℝ) * x + h j * y + h k * w = 0) : minor3 i j k f g h = 0 := by
  have e : (minor3 i j k f g h : ℝ) * x = 0 := by
    unfold minor3
    push_cast
    linear_combination ((g j : ℝ) * h k - g k * h j) * hf +
      ((h j : ℝ) * f k - h k * f j) * hg + ((f j : ℝ) * g k - f k * g j) * hh
  exact_mod_cast (mul_eq_zero.mp e).resolve_right hx

def p (a b : ℕ) := value (F.showrow a b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma project (a b : ℕ) (d : ℕ → ℝ) :
    ∑ i ∈ I, (p a b i : ℝ) * lin d i = 330254320 * obs (F.showrow a b) d := by
  exact OV03.pairing (C := F.showrow a b) (filter_subset _ _) d

def barred (a b i : ℕ) : Prop :=
  F.EdgeBound.adj (F.word a b) (PairErasure.code i) ≠ true ∧ F.showrow a b ≠ row i
instance (a b i : ℕ) : Decidable (barred a b i) := by unfold barred; infer_instance
def ban (a b i j k : ℕ) : Prop := barred a b i ∨ barred a b j ∨ barred a b k
instance (a b i j k : ℕ) : Decidable (ban a b i j k) := by unfold ban; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
lemma test2 : ∀ a ∈ ({2,5} : Finset ℕ), ∀ t ∈ OV03.pairs,
    ∃ b ∈ range 2, ban a b t.1 t.2 t.2 ∧ z 171 t.1 * p a b t.2 ≠ z 171 t.2 * p a b t.1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
lemma test3 : ∀ t ∈ OV03.triples, ∀ a ∈ ({2,5} : Finset ℕ),
    (∃ b ∈ range 2, ban a b t.1 t.2.1 t.2.2 ∧
      minor3 t.1 t.2.1 t.2.2 (col weightA) (col weightB) (p a b) ≠ 0) ∨
    (ban a 0 t.1 t.2.1 t.2.2 ∧ ban a 1 t.1 t.2.1 t.2.2 ∧
      minor3 t.1 t.2.1 t.2.2 (z 171) (p a 0) (p a 1) ≠ 0) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma forced {a b i : ℕ} {w v : ℕ → ℝ} (hw : Pos w) (hv : Pos v)
    (h : same (M ∪ F.couple a) w v) (hb : b ∈ range 2)
    (hi : row i ∈ diff M w v) (hc : barred a b i) :
    obs (F.showrow a b) (fun x => w x - v x) = 0 := by
  have flip (C : Finset ℕ) (hc' : C ∈ M ∪ F.couple a) (hn : obs C w ≠ obs C v) :
      obs C (fun x => w x + v x) = 0 := by
    have he : obs C w = -obs C v := (sq_eq_sq_iff_eq_or_eq_neg.mp (h C hc')).resolve_left hn
    rw [obs_plus,he,neg_add_cancel]
  rw [obs_minus,sub_eq_zero]
  by_contra hn
  have ha := flip (F.showrow a b) (mem_union_right _ (mem_image_of_mem (F.showrow a) hb)) hn
  obtain ⟨hs,ne⟩ := mem_filter.mp hi
  have hz := flip _ (mem_union_left _ hs) ne
  exact hc.1 (F.EdgeBound.adj_ok (i := F.word a b) (j := PairErasure.code i) (m := fun x => w x + v x)
    (fun x hx => add_pos (hw x hx) (hv x hx)) ha hz hc.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma fixed {a b i j k : ℕ} {w v : ℕ → ℝ} (hw : Pos w) (hv : Pos v)
    (h : same (M ∪ F.couple a) w v) (hb : b ∈ range 2)
    (hi : row i ∈ diff M w v) (hj : row j ∈ diff M w v) (hk : row k ∈ diff M w v)
    (hc : ban a b i j k) :
    ∑ t ∈ I, (p a b t : ℝ) * lin (fun x => w x - v x) t = 0 := by
  rw [project]
  rcases hc with e|e|e
  · rw [forced hw hv h hb hi e,mul_zero]
  · rw [forced hw hv h hb hj e,mul_zero]
  · rw [forced hw hv h hb hk e,mul_zero]

end OY1.PosCheck
