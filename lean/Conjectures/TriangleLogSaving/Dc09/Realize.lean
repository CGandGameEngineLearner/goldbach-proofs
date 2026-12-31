import Conjectures.TriangleLogSaving.Dc09.Size
import Conjectures.TriangleLogSaving.Dc09.Rectangle
import Conjectures.TriangleLogSaving.Dc09.Caps

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Dike

open scoped Topology

open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem coord (g : Region K Z N D X V d δ u) {x : ℕ} (hx : x < K^2) (b : Bool) :
    (x:ℝ)*pitch K ≤ offset K u x b ∧
    offset K u x b + wid K u ≤ (x+1:ℝ)*pitch K ∧
    0 ≤ offset K u x b ∧ offset K u x b + wid K u ≤ H ∧ wid K u ≤ u := by
  obtain ⟨hp,he,ha,_,_,hw⟩ := psize g
  have h : (x:ℝ)+1 ≤ (K:ℝ)^2 := by exact_mod_cast hx
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by have := g.k;omega)
  have hu := g.up
  have hu' := g.us
  have ho : (x:ℝ)*pitch K ≤ offset K u x b ∧
      offset K u x b + wid K u ≤ (x+1:ℝ)*pitch K := by
    unfold offset wid
    split <;> constructor <;> nlinarith
  refine ⟨ho.1,ho.2,le_trans (by positivity) ho.1,?_,?_⟩
  · rw [← he, mul_comm (pitch K)]
    exact ho.2.trans (mul_le_mul_of_nonneg_right h hp.le)
  · nlinarith

theorem allOK (g : Region K Z N D X V d δ u) :
    ∀ i ≤ 2*K+1, ∀ x < K^2, ∀ b, ok Z (spanH (wid K u)) (baseP K V d u i x b) := by
  intro i hi x hx b
  obtain ⟨_,_,hl,hr,hu⟩ := coord g hx b
  exact rectOK g hi (by linarith [g.up]) (by linarith [g.up]) (psize g).2.2.2.1 hu

private theorem mix (g : Region K Z N D X V d δ u) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ H) (hst : s ≤ t) :
    (Z:ℝ)/8 ≤ atH V d i s * atH V d (i+1) t ∧
    atH V d i s * atH V d (i+1) t ≤ 2*(Z:ℝ)/3 ∧
    wt i * X / 2 ≤ atH V d i s * atH V d (i+1) t := by
  have xp := g.posX
  have hz : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
  have hz' : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hn := g.half
  have hh : exp H = 2 := exp_log (by norm_num)
  rw [at_prod g]
  unfold wt
  split
  · have l : 1/2 ≤ exp (s-t) := by
      simpa [exp_neg,hh,one_div] using exp_le_exp.mpr (by linarith : -H ≤ s-t)
    have r : exp (s-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  · have l : 1 ≤ exp (t-s) := one_le_exp_iff.mpr (by linarith)
    have r : exp (t-s) ≤ 2 := (exp_le_exp.mpr (by linarith : t-s ≤ H)).trans hh.le
    refine ⟨?_,?_,?_⟩ <;> nlinarith


private theorem close_cell (g : Region K Z N D X V d δ u)
    {i x y : ℕ} (hp : Permit K (edgeN K δ) i x y)
    (hc : near K i x y) :
    (y+1:ℝ)*pitch K - (x:ℝ)*pitch K ≤ 2*u := by
  have hu := g.up
  have hN := (sizeN g).2.2.1
  obtain ⟨hb,he,ha,-⟩ := psize g
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by have := g.k;omega)
  have h1 : pitch K ≤ u/100 := by nlinarith
  rcases hc with h|h|h
  · have t : (y:ℝ)+1 ≤ edgeN K δ := by exact_mod_cast hp.2.2.1 h
    nlinarith [g.small, show 0 ≤ (x:ℝ)*pitch K by positivity]
  · have t : (K:ℝ)^2 ≤ (x:ℝ)+edgeN K δ := by exact_mod_cast hp.2.2.2.2.2 h
    have v : (y:ℝ)+1 ≤ (K:ℝ)^2 := by exact_mod_cast hp.2.1
    nlinarith [g.small]
  · have t : (y:ℝ) ≤ (x:ℝ)+K := by exact_mod_cast h
    nlinarith

private theorem lowerP (g : Region K Z N D X V d δ u) {i x y : ℕ}
    (hi : i ≤ 2*K) (hp : Permit K (edgeN K δ) i x y) {a b : ℝ}
    (hl : 0 ≤ a) (hr : b ≤ H) (hab : a ≤ b)
    (hx : (x:ℝ)*pitch K ≤ a) (hy : b ≤ (y+1:ℝ)*pitch K) :
    (1-10*u)*wt i*X*(rateR K i x y*r K i) ≤ atH V d i a * atH V d (i+1) b := by
  have hu := g.up
  have xh := g.posX
  have hh := (wt_bd i).1
  obtain ⟨r1,r2⟩ := (ar (by have := g.k; omega) hi).2.2
  have r0 : 0 < r K i := by linarith
  have hpos : 0 ≤ wt i * X := mul_nonneg (by linarith) xh.le
  unfold rateR
  split
  next h =>
    rw [one_div,inv_mul_cancel₀ r0.ne',mul_one,at_prod g,mul_assoc (1-10*u),mul_comm (1-10*u)]
    have hh' := close_cell g hp h
    apply mul_le_mul_of_nonneg_left _ hpos
    exact (expStep g.up g.us (by split <;> rw [abs_le] <;> constructor <;> linarith)).1
  next =>
    refine le_trans ?_ (mix g i hl hr hab).2.2
    rw [one_mul]
    have h : (1-10*u)*r K i ≤ 1/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h hpos]

theorem payCell (g : Region K Z N D X V d δ u) (U : ℕ → Set ℕ) :
    ∀ i ≤ 2*K, ∀ x y, Permit K (edgeN K δ) i x y → ∀ b,
       price K N X u * rateR K i x y *
         (max (F K Z V d u U i x b - F K Z V d u U (i+1) y (peer K i x y b)) 0 - 1/(log Z)^3) ≤
             (payment K Z N V d u U i x y b : ℝ) := by
  intro i hi x y hp b
  let s := offset K u x b
  let t := offset K u y (peer K i x y b)
  let h := wid K u
  have hx := hp.1.trans hp.2.1
  have hy := hp.2.1
  obtain ⟨hs,hs',hl,hl',hu⟩ := coord g hx b
  obtain ⟨ht,ht',hr,hr',_⟩ := coord g hy (peer K i x y b)
  have h0 : 0 < h := (psize g).2.2.2.2.1
  have hst : s+h ≤ t := (hs'.trans (mul_le_mul_of_nonneg_right
    (show (x:ℝ)+1 ≤ y by exact_mod_cast hp.1) (psize g).1.le)).trans ht
  have hh (a b : ℝ) (ha : s ≤ a ∧ a ≤ s+h) (hb : t ≤ b ∧ b ≤ t+h) :
      (Z:ℝ)/8 ≤ atH V d i a * atH V d (i+1) b ∧
      atH V d i a * atH V d (i+1) b ≤ 2*(Z:ℝ)/3 ∧
      (1-10*u)*wt i*X*(rateR K i x y*r K i) ≤ atH V d i a * atH V d (i+1) b := by
    have l := le_trans hl ha.1
    have r := le_trans hb.2 hr'
    have e := ha.2.trans (hst.trans hb.1)
    exact ⟨(mix g i l r e).1,(mix g i l r e).2.1,
      lowerP g hi hp l r e (hs.trans ha.1) (hb.2.trans ht')⟩
  have he (x : ℝ) (p : Prop) [Decidable p] : x ≤ (if p then x else x+h) ∧
      (if p then x else x+h) ≤ x+h := by split <;> constructor <;> linarith
  have he' (x : ℝ) (p : Prop) [Decidable p] : x ≤ (if p then x+h else x) ∧
      (if p then x+h else x) ≤ x+h := by split <;> constructor <;> linarith
  have a := hh _ _ (he s (i % 2=0)) (he t ((i+1) % 2=0))
  have a' := hh _ _ (he' s (i % 2=0)) (he' t ((i+1) % 2=0))
  have ra : 1 ≤ rateR K i x y ∧ rateR K i x y ≤ 5 := by
    obtain ⟨l,r'⟩ := (ar (by have := g.k;omega) hi).2.2
    have r0 : 0 < r K i := by linarith
    unfold rateR
    split
    · rw [le_div_iff₀ r0,div_le_iff₀ r0]
      constructor <;> linarith
    · norm_num
  exact rectDown g hi (s := s) (t := t) (h := h)
    (le_trans (neg_nonpos.mpr g.up.le) hl) (hl'.trans (le_add_of_nonneg_right g.up.le))
    (le_trans (neg_nonpos.mpr g.up.le) hr) (hr'.trans (le_add_of_nonneg_right g.up.le))
    (psize g).2.2.2.1 hu a.1 (by rw [tips,tips];exact a'.2.1)
    ra.1 ra.2 a.2.2 (U i) (U (i+1))

end Dike
