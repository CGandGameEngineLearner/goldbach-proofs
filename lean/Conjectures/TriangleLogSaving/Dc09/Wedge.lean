import Conjectures.TriangleLogSaving.Dc09.Rectangle
import Conjectures.TriangleLogSaving.Dc09.Factor

noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

def sector (Z N : ℕ) (V d : ℝ) (i : ℕ) (s a : ℝ) :=
  (Icc 1 Z ×ˢ Icc 1 Z).filter fun e =>
    e.1.Prime ∧ e.2.Prime ∧ (N-e.1*e.2).Prime ∧
    s ≤ height V d i e.1 ∧ height V d i e.1 ≤ height V d (i+1) e.2 ∧ height V d (i+1) e.2 ≤ s+a

private theorem triangleCover (P : Finset (ℕ × ℕ)) (B : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℝ)
    (hc : ∀ e ∈ P, ∃ y < K, ∃ x ≤ y, e ∈ B x y)
    (hb : ∀ y < K, ∀ x ≤ y, ((B x y).card:ℝ) ≤ C) :
    (P.card:ℝ) ≤ (K:ℝ)*(K+1)/2*C := by
  have sub : P ⊆ (range K).biUnion (fun y => (range (y+1)).biUnion fun x => B x y) := by
    intro e he
    obtain ⟨y,hy,x,hx,h⟩ := hc e he
    exact mem_biUnion.mpr ⟨y,mem_range.mpr hy,mem_biUnion.mpr
      ⟨x,mem_range.mpr (by omega),h⟩⟩
  have hnum : P.card ≤ ∑ y ∈ range K, ∑ x ∈ range (y+1), (B x y).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  have calcSum (k : ℕ) : (∑ y ∈ range k, ∑ _x ∈ range (y+1), C) = (k:ℝ)*(k+1)/2*C := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
      ring
  rw [← calcSum]
  have h := Nat.cast_le (α := ℝ) |>.mpr hnum
  push_cast at h
  exact h.trans (sum_le_sum fun y hy => sum_le_sum fun x hx =>
    hb y (mem_range.mp hy) x (Nat.le_of_lt_succ (mem_range.mp hx)))

private theorem binCover {s a b : ℝ} (hk : 1 ≤ K) (hu : 0 < u)
    (hp : 0 < b) (ha : K*b = a) :
    ∃ j : ℝ → ℕ, Monotone j ∧ ∀ x : ℝ, s ≤ x → x ≤ s+a →
      j x < K ∧ s+((j x:ℝ)-u)*b < x ∧ x < s+((j x:ℝ)-u)*b+(1+2*u)*b := by
  let j := fun x : ℝ => min (K-1) ⌊(x-s)/b⌋₊
  refine ⟨j, fun x y h => min_le_min le_rfl (Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hp.le)), ?_⟩
  intro x hx hx'
  have h1 : (j x:ℝ) ≤ (x-s)/b :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hp.le))
  have h2 : (x-s)/b ≤ (j x:ℝ)+1 := by
    unfold j
    rw [Nat.cast_min]
    rcases le_total ((K-1:ℕ):ℝ) (⌊(x-s)/b⌋₊:ℝ) with h|h
    · rw [min_eq_left h,Nat.cast_sub hk,Nat.cast_one,sub_add_cancel]
      exact (div_le_iff₀ hp).mpr (by linarith)
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  have ub := mul_pos hu hp
  exact ⟨lt_of_le_of_lt (min_le_left _ _) (by omega),by linarith [(le_div_iff₀ hp).mp h1],
    by linarith [(div_le_iff₀ hp).mp h2]⟩

private theorem wedgeNum {k b c r' : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000)
    (hk : 0 < k) (hr : 1 ≤ u*k) (hc : 0 ≤ c) (hp : 0 < r') :
    k*(k+1)/2*(c*(1+30*u)*((1+2*u)*b)^2/r') ≤ c*(1+100*u)*(k*b)^2/(2*r') := by
  have h2 : u^2 ≤ u/100 := by nlinarith
  have h3 : u^3 ≤ u^2/100 := by nlinarith [mul_le_mul_of_nonneg_left h2 hu.le]
  have h4 : u^4 ≤ u^3/100 := by nlinarith [mul_le_mul_of_nonneg_left h3 hu.le]
  have h : (1+u)*(1+30*u)*(1+2*u)^2 ≤ 1+100*u := by linarith
  calc
    _ ≤ k*(k*(1+u))/2*(c*(1+30*u)*((1+2*u)*b)^2/r') := by gcongr; linarith
    _ = ((1+u)*(1+30*u)*(1+2*u)^2)*(c*(k*b)^2/(2*r')) := by ring
    _ ≤ (1+100*u)*(c*(k*b)^2/(2*r')) := by gcongr
    _ = _ := by ring

theorem wedge (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K) {s a : ℝ}
    (hs : 0 ≤ s) (ht : s+a ≤ H) (ha : 1 ≤ 10*(K:ℝ)*a) (hu : a ≤ u/2) :
    ((sector Z N V d i s a).card:ℝ) ≤ normC K N X * (1+100*u) * a^2 / (2*r K i) := by
  have uk := g.up
  have hk : 1 ≤ K := le_trans (by decide) g.k
  have kp : (0:ℝ) < K := by positivity
  have kl : (10:ℝ) ≤ K := by exact_mod_cast le_trans (by decide : 10 ≤ 1000000) g.k
  have ap : 0 < a := pos_of_mul_pos_right (by linarith : 0 < 10*(K:ℝ)*a) (by positivity)
  let b := a / K
  have bp : 0 < b := by unfold b; positivity
  have eq : K*b = a := by unfold b; field_simp
  have ba : b ≤ a := by nlinarith
  let h := (1+2*u)*b
  have hp : 0 < h := by unfold h; positivity
  have hh : h ≤ u := by unfold h; nlinarith [g.us]
  have hl : 1 ≤ h*(log Z)^3 := by
    have h1 : 10*(K:ℝ)*a = b*(10*K*K) := by rw [← eq]; ring
    have h2 : 10*(K:ℝ)*K ≤ (log Z)^3 := by
      calc
        _ ≤ (K:ℝ)*K*K := by gcongr
        _ = (K:ℝ)^3 := by ring
        _ ≤ _ := by gcongr; exact g.l
    rw [h1] at ha
    exact ha.trans (mul_le_mul (by unfold h; nlinarith : b ≤ h) h2 (by positivity) hp.le)
  let l := fun j : ℕ => s+((j:ℝ)-u)*b
  have bd (j : ℕ) (hj : j < K) : -u ≤ l j ∧ l j+h ≤ H+u ∧ s-u*b ≤ l j ∧ l j ≤ s+a-u*b := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) bp.le
    rw [Nat.cast_succ] at h1
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) bp.le
    have h3 : u*b ≤ u := mul_le_of_le_one_right uk.le (by linarith [g.us])
    unfold l h
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  let B := fun x y => arc Z N (spanH h) (lo V d i (l x) h) (spanH h) (lo V d (i+1) (l y) h)
  have hc : 0 ≤ normC K N X := by
    have hsg := g.one
    have hX := g.posX
    unfold normC lengthL
    rw [← g.base]
    exact div_nonneg (mul_nonneg (by linarith) hX.le) (pow_nonneg (by linarith [g.large]) _)
  have hr : 0 < r K i := by linarith [(ar hk hi).2.2.1]
  have hn := wedgeNum (b := b) uk g.us kp (by linarith [g.roomK]) hc hr
  rw [eq] at hn
  refine le_trans (triangleCover _ B _ ?_ ?_) hn
  · obtain ⟨j,mono,cover⟩ := binCover (s := s) hk uk bp eq
    rintro ⟨p,q⟩ he
    obtain ⟨hm,pp,qp,pr,hp1,hpq,hq1⟩ := mem_filter.mp he
    obtain ⟨mp,mq⟩ := mem_product.mp hm
    obtain ⟨_,xp,xq⟩ := cover _ hp1 (hpq.trans hq1)
    obtain ⟨yk,yp,yq⟩ := cover _ (hp1.trans hpq) hq1
    exact ⟨_,yk,_,mono hpq,mem_filter.mpr ⟨mem_product.mpr
      ⟨memberH g.toSite _ _ _ pp (mem_Icc.mp mp).2 xp xq,
       memberH g.toSite _ _ _ qp (mem_Icc.mp mq).2 yp yq⟩,pr⟩⟩
  · intro y hy x hx
    obtain ⟨xl,xh,x1,x2⟩ := bd x (hx.trans_lt hy)
    obtain ⟨yl,yh,y1,y2⟩ := bd y hy
    have hxy : |l x-l y| ≤ 2*u := by rw [abs_le]; constructor <;> linarith
    obtain ⟨hL,hR,hU⟩ := rectNear g i hp.le hh hxy
    exact rectUp g hi xl xh yl yh hl hh hL hR hU

end Dike
