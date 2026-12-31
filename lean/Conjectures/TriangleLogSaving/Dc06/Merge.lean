import Conjectures.TriangleLogSaving.Dc06.Track
import Conjectures.TriangleLogSaving.Dc06.Scopes
import Conjectures.TriangleLogSaving.Dc06.Ports

-- Adapted from our earlier DB12 Merge and DC07 geometry.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Spill

open scoped Topology

open Lanes Wdg
variable {m b K Z N D : ℕ} {X V d δ u : ℝ}

variable {s t : ℕ × ℕ}

private theorem matchMid {j i : ℕ} (hi : 2 ≤ i) (he : i < 2*K) :
    width m K i δ = wide K i δ ∧ mark m K s t j i V d δ = pos K V δ j i := by
  simp [width,wide,mark,show i ≠ 1 by omega,show i ≠ 2*K by omega,
    show ¬(i ≤ 1 ∨ 2*K ≤ i) by omega,show i ≠ 0 by omega,show i ≠ 2*K+1 by omega]

private theorem matchLayer {j i : ℕ} (hi : 2 ≤ i) (he : i < 2*K) :
    level m K Z s t j i V d δ = layer K Z V δ j i := by
  unfold level layer
  rw [(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) hi he).1,(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) hi he).2]

private theorem joinEdge (g : Env m K Z N D X V d δ u) {a : ℕ × ℕ}
    {W : ℝ}
    (hl : (93/100)*V ≤ P m a V δ) (hu : (1+A m δ)*P m a V δ ≤ V)
    (h1 : 57/100*d ≤ W) (h2 : W ≤ 86/100*d) :
    X ≤ 2*(P m a V δ*W) ∧ ((1+A m δ)*P m a V δ)*((1+h K)*W) ≤ X := by
  have hv := g.vp
  have hd : 0 < d := by linarith [g.gap]
  have hm := g.k
  have hs : h K ≤ 1/100 := by
    have hk : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    unfold h
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hw : 0 < W := by linarith
  have ht : (1+h K)*W ≤ d := by nlinarith
  have hp : 0 < P m a V δ := by linarith
  rw [← g.prod]
  constructor
  · have hx := mul_le_mul hl h1 (by positivity) hp.le
    linarith [mul_pos hv hd]
  · have hy : 0 ≤ (1+h K)*W := by unfold h; positivity
    exact mul_le_mul hu ht hy hv.le

private theorem endsMid (g : Env m K Z N D X V d δ u) {j : ℕ} (hj : j < K) :
    (57/100*d ≤ pos K V δ j 2 ∧ pos K V δ j 2 ≤ 86/100*d) ∧
    57/100*d ≤ pos K V δ j (2*K-1) ∧ pos K V δ j (2*K-1) ≤ 86/100*d := by
  have hk := g.k
  have hd : 0 < d := by linarith [g.gap,g.vp]
  obtain ⟨l,r,s,t⟩ := lr hk hj (show K-1 ≤ K by omega)
  have h0 : K-1 ≠ 0 := by omega
  have h1 : K-1 ≠ K := by omega
  have h2 : ¬Even (2*K-1) := by rw [Nat.even_iff];omega
  have h3 : 2*K-1 ≠ 2*K+1 := by omega
  have h4 : (2*K-1)/2 = K-1 := by omega
  have de := g.dy.symm
  simp [pos,show Even (2:ℕ) by decide,h2,h3,h4,Lanes.A,Lanes.B,h0,h1,de]
  constructor <;> constructor <;> nlinarith

private theorem pairC (g : Env m K Z N D X V d δ u) {j i : ℕ} (hj : j < K)
    (lo : 2 ≤ i) (hi : i+1 < 2*K) :
    let v := fun i => mark m K s t j i V d δ
    let a := fun i => width m K i δ
    X ≤ 2*(v i*v (i+1)) ∧ ((1+a i)*v i)*((1+a (i+1))*v (i+1)) ≤ X := by
  dsimp only
  rw [(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) lo (by omega : i < 2*K)).1,(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) lo (by omega : i < 2*K)).2,
    (matchMid (V := V) (d := d) (j := j) (s := s) (t := t) (by omega : 2 ≤ i+1) hi).1,(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) (by omega : 2 ≤ i+1) hi).2]
  exact corner g.toSite hj (by omega)


private theorem area (g : Env m K Z N D X V d δ u) {c f : ℕ}
    (hs : valid b m c s) (ht : valid b m f t) {j i : ℕ} (hj : j < K) (hi : i ≤ 2*K+1) :
    (sizeOK Z (width m K i δ) (mark m K s t j i V d δ) ∧
    (N:ℝ) < (mark m K s t j i V d δ)^3) ∧
    ∀ p ∈ level m K Z s t j i V d δ, D < p ↔ i = 0 ∨ i = 2*K+1 := by
  have hk := g.k
  have main {a : ℕ × ℕ} {n : ℕ} (ha : valid b m n a) (z) (hz : z = 0 ∨ z = 1/2) :
      (sizeOK Z (B m δ) (Q m a d δ z) ∧ (N:ℝ) < (Q m a d δ z)^3) ∧
      ∀ p ∈ band Z (B m δ) (Q m a d δ z), D < p := by
    obtain ⟨_,hq,hp,_,hpv,hQ,_⟩ := ports g ha z hz
    have hv := g.vp
    have hv' : V < Q m a d δ z := by linarith [g.gap,g.low]
    rw [← g.cube]
    refine ⟨⟨hq,pow_lt_pow_left₀ ?_ (by positivity) (by decide)⟩,?_⟩
    · exact lt_of_le_of_lt (mul_le_of_le_one_right hv.le
        (exp_le_one_iff.mpr (by linarith [g.pos]))) hv'
    · intro p h
      exact_mod_cast hQ.trans_le (mem_filter.mp h).2.2.1
  have small {a : ℕ × ℕ} {n : ℕ} (ha : valid b m n a) : (sizeOK Z (A m δ) (P m a V δ) ∧ (N:ℝ) < (P m a V δ)^3) ∧
      ∀ p ∈ band Z (A m δ) (P m a V δ), p ≤ D := by
    obtain ⟨ha,_,hp,_,hv,_⟩ := ports g ha 0 (.inl rfl)
    refine ⟨⟨ha,hp⟩,fun p h => ?_⟩
    exact_mod_cast (show (p:ℝ) ≤ D by linarith [(mem_filter.mp h).2.2.2,g.gap,g.low,g.vp])
  by_cases e : i = 0 ∨ i = 2*K+1
  · rcases e with rfl|rfl
    · simpa [width,mark,level] using main hs 0 (.inl rfl)
    · simpa [width,mark,level] using main ht (1/2) (.inr rfl)
  obtain ⟨e₀,e₁⟩ := not_or.mp e
  by_cases b₁ : i = 1
  · subst i
    simpa [level,mark,width,show K ≠ 0 by omega,show 2*K ≠ 1 by omega,show 1 ≠ 2*K by omega] using small hs
  by_cases b₂ : i = 2*K
  · subst i
    simpa [level,mark,width,show K ≠ 0 by omega,show 2*K ≠ 1 by omega,show 1 ≠ 2*K by omega] using small ht
  have lo : 2 ≤ i := by omega
  have he : i < 2*K := by omega
  obtain ⟨⟨hu,hc,ha,hb⟩,hd⟩ := scopes g.toSite hj hi
  rw [matchLayer lo he, (matchMid (V := V) (d := d) (j := j) (s := s) (t := t) lo he).1,(matchMid lo he).2]
  exact ⟨⟨⟨hu,ha,hb⟩,hc⟩,hd⟩

private theorem geom (g : Env m K Z N D X V d δ u) {c f : ℕ}
    (hs : valid b m c s) (ht : valid b m f t) {j i : ℕ} (hj : j < K) (hi : i ≤ 2*K) :
    let v := fun i => mark m K s t j i V d δ
    let a := fun i => width m K i δ
    X ≤ 2*(v i*v (i+1)) ∧ ((1+a i)*v i)*((1+a (i+1))*v (i+1)) ≤ X := by
  have hk := g.k
  have main {a : ℕ × ℕ} {n : ℕ} (ha : valid b m n a) (z) (hz : z = 0 ∨ z = 1/2) :
      X ≤ 2*(P m a V δ*Q m a d δ z) ∧
      ((1+A m δ)*P m a V δ)*((1+B m δ)*Q m a d δ z) ≤ X := by
    obtain ⟨_,_,_,_,_,_,_,hl,hr⟩ := ports g ha z hz
    have hx : 0 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) N,g.half]
    exact ⟨by nlinarith [g.sm],hr⟩
  by_cases e : i = 0
  · subst i
    simpa [mark,width,show K ≠ 0 by omega,show 2*K ≠ 1 by omega,show 1 ≠ 2*K by omega,mul_comm] using main hs 0 (.inl rfl)
  by_cases e' : i = 2*K
  · subst i
    simpa [mark,width,show K ≠ 0 by omega,show 2*K ≠ 1 by omega,show 1 ≠ 2*K by omega] using main ht (1/2) (.inr rfl)
  by_cases e1 : i = 1
  · subst i
    dsimp only
    rw [(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) (le_refl 2) (by omega : 2 < 2*K)).1,
      (matchMid (le_refl 2) (by omega : 2 < 2*K)).2]
    obtain ⟨_,_,_,hl,hu,_⟩ := ports g hs 0 (.inl rfl)
    have h2 := (endsMid g hj).1
    simpa [mark,width,wide,show K ≠ 0 by omega,show 2*K ≠ 1 by omega,show 1 ≠ 2*K by omega,show ¬(2*K ≤ 2) by omega] using
      joinEdge g hl hu h2.1 h2.2
  by_cases e2 : i+1 = 2*K
  · dsimp only
    rw [e2,(matchMid (V := V) (d := d) (j := j) (s := s) (t := t) (by omega : 2 ≤ i) (by omega : i < 2*K)).1,
      (matchMid (by omega : 2 ≤ i) (by omega : i < 2*K)).2,
      show wide K i δ = h K by simp [wide,show ¬(i ≤ 1 ∨ 2*K ≤ i) by omega],
      show i = 2*K-1 by omega]
    obtain ⟨_,_,_,hl,hu,_⟩ := ports g ht 0 (.inl rfl)
    have h2 := (endsMid g hj).2
    simpa [mark,width,show K ≠ 0 by omega,show 2*K ≠ 1 by omega,show 1 ≠ 2*K by omega,mul_comm] using joinEdge g hl hu h2.1 h2.2
  exact pairC g hj (by omega) (by omega)


theorem build (g : Env m K Z N D X V d δ u) {s t : ℕ × ℕ} {i j : ℕ}
    (hs : valid b m i s) (ht : valid b m j t) : Route m K Z N D X V d δ u s t :=
  ⟨g,fun _ hj _ hi => (area g hs ht hj hi).1,fun _ hj _ hi => geom g hs ht hj hi,
    fun _ hj _ hi => (area g hs ht hj hi).2⟩

end Spill
