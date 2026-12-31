import Conjectures.TriangleLogSaving.Dc09.Mesh
import Conjectures.TriangleLogSaving.Dc09.Zone

-- Uses the DC06 bands in our logarithmic height coordinates.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

def InCell (K Z : ℕ) (V d u : ℝ) (i x : ℕ) (b : Bool) (p : ℕ) : Prop :=
   p ∈ band Z (spanH (wid K u)) (baseP K V d u i x b)

private theorem pitchFacts (g : Region K Z N D X V d δ u) :
    0 < pitch K ∧ (K:ℝ)^2 * pitch K = H ∧ 1/(K:ℝ)^4 ≤ u/4 * pitch K := by
  have hk : (1000000:ℝ) ≤ K := by exact_mod_cast g.k
  have hk0 : (0:ℝ) < K := by linarith
  have hH : 1/2 ≤ H := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    unfold H
    linarith
  have h1 : 8 ≤ u * (K:ℝ)^2 := by
    nlinarith [g.roomK, mul_le_mul_of_nonneg_left (show (K:ℝ) ≤ (K:ℝ)^2 by nlinarith) g.up.le]
  unfold pitch
  refine ⟨div_pos (by linarith) (by positivity), by field_simp, ?_⟩
  field_simp
  nlinarith [mul_le_mul h1 hH (by norm_num) (by linarith)]

theorem inside (g : Region K Z N D X V d δ u) {i x p : ℕ} {b : Bool}
    (hx : x < K^2) (hp : InCell K Z V d u i x b p) :
    p.Prime ∧ 1/((K:ℝ)^4) ≤ height V d i p ∧ height V d i p ≤ H-1/((K:ℝ)^4) ∧
      (x:ℝ)*pitch K < height V d i p ∧ height V d i p < (x+1:ℝ)*pitch K := by
  obtain ⟨hpr, hl, hr⟩ := bnd g.toSite i (offset K u x b) (wid K u) hp
  obtain ⟨ht, he, hw⟩ := pitchFacts g
  have hx' : (x:ℝ)+1 ≤ (K:ℝ)^2 := by exact_mod_cast (show x+1 ≤ K^2 by omega)
  have hx1 := mul_le_mul_of_nonneg_right hx' ht.le
  have hx0 : 0 ≤ (x:ℝ) * pitch K := by positivity
  have hp0 := mul_pos g.up ht
  refine ⟨hpr, ?_⟩
  cases b <;> simp only [offset, wid, Bool.false_eq_true, ↓reduceIte] at hl hr <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem halves (g : Region K Z N D X V d δ u) {i x p : ℕ} {b : Bool}
    (hp : InCell K Z V d u i x b p) :
    ((2*x+b.toNat:ℕ):ℝ)*pitch K < 2*height V d i p ∧
      2*height V d i p < (((2*x+b.toNat:ℕ):ℝ)+1)*pitch K := by
  obtain ⟨_, hl, hr⟩ := bnd g.toSite i (offset K u x b) (wid K u) hp
  have ht := mul_pos g.up (pitchFacts g).1
  cases b <;> norm_num [offset, wid] at hl hr ⊢ <;> constructor <;> linarith

theorem uniqueCell (g : Region K Z N D X V d δ u) {i j x y p : ℕ} {b c : Bool}
    (hi : i ≤ 2*K+1) (hj : j ≤ 2*K+1) (hx : x < K^2) (hy : y < K^2)
    (hp : InCell K Z V d u i x b p) (hq : InCell K Z V d u j y c p) :
    (i=j ∧ x=y ∧ b=c) ∨ (i+j=2*K+1 ∧ x+y+1=K^2 ∧ b = !c) := by
  obtain ⟨hpr, ha, hb, _⟩ := inside g hx hp
  obtain ⟨_, hc, hd, _⟩ := inside g hy hq
  have hk := g.k
  have hw : 0 < 1/(K:ℝ)^4 := by positivity
  obtain ⟨hl, hr⟩ := halves g hp
  obtain ⟨hl', hr'⟩ := halves g hq
  obtain ⟨ht, he, _⟩ := pitchFacts g
  have step (a b : ℕ) (h : (a:ℝ)*pitch K < (b:ℝ)*pitch K) : a < b := by
    exact_mod_cast (lt_of_mul_lt_mul_right h ht.le)
  rcases sameH g.toSite hi hj hpr.pos ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ with h | h
  · subst j
    have h1 := step (2*x+b.toNat) (2*y+c.toNat+1) (by push_cast; push_cast at hl hr'; linarith)
    have h2 := step (2*y+c.toNat) (2*x+b.toNat+1) (by push_cast; push_cast at hl' hr; linarith)
    left
    cases b <;> cases c <;> simp at h1 h2 ⊢ <;> omega
  · have hj' : height V d j p = H - height V d i p := by
      rw [show j = 2*K+1-i by omega, echoH g.toSite hi hpr.pos]
    push_cast at hl hr hl' hr'
    have h1 := step (2*x+b.toNat+(2*y+c.toNat)) (2*K^2) (by push_cast; linarith)
    have h2 := step (2*K^2) (2*x+b.toNat+(2*y+c.toNat)+2) (by push_cast; linarith)
    right
    cases b <;> cases c <;> simp at h1 h2 ⊢ <;> omega

end Dike
