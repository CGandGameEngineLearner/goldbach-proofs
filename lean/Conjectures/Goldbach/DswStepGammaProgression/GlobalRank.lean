import Conjectures.Goldbach.DswStepGammaProgression.GaloisMass

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

theorem global_rank (hp : 2 ≤ p) (h : Regular b τ x y) (hd : d < t)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hr : PowerData (signal b (t+1+s) d τ x y) r a c) :
    (s+12) * (∑ z ∈ r,a z) ≤ 11*(s+2)*row (t+1) d s := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  have hg := h.growth (by omega) (by omega : d < t+1) s
  refine (hr.mass_bound hg).trans (Nat.mul_le_mul_left _ ?_)
  have hs := low_plus h hp hd (Nat.le_add_right (t+1) s)
    (light (GpFruit.radius p s ^ b) r) ?_ hr (filter_subset _ _)
  · simpa only [Nat.add_sub_cancel_left] using hs
  intro z hz
  rw [Nat.add_sub_cancel_left]
  exact (mem_filter.mp hz).2

theorem higher_rank {N C : ℕ} (h : (u+12)*N ≤ 11*(u+2)*C) (hu : u ≤ s+1) :
    N ≤ 11*(s+3)*C / (s+13) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hm := Nat.mul_le_mul_right (s+13) h
  have hl := Nat.mul_le_mul_right C hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u+12 by omega)
  nlinarith

theorem tier_relaxed (hp : 2 ≤ p) (hd : d+1 < t) :
    Tier p b t s d (11*(s+3)) (s+13) := by
  intro e he u hu α β h
  cases t with
  | zero => omega
  | succ t =>
    have he' : e < t := by omega
    obtain ⟨r,a,c,hr⟩ := finite_signal h hp he' u
    exact hr.sheet _ (higher_rank (global_rank hp h he' hr) hu)

theorem global_negative (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd : d+1 < t)
    (hd₀ : PowerData (signal b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ 11*(s+3)*(t.choose d * Small.B t s) / (s+13) := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩
  exact bounded_negative hp h (pow_orderOf_eq_one τ) (by omega) rfl hd₀
    (by omega) (tier_relaxed hp hd) ι hu hr

def reduced (q : ℝ) (t d s : ℕ) :=
  let first := 11*(s+2)*row (t+1) d s / (s+12)
  let second := 11*(s+3)*(t.choose d * Small.B t s) / (s+13)
  (first:ℝ) * Real.sqrt q^(s+1) + (second:ℝ) * (10/9 * Real.sqrt q^(s+1))

theorem all_mass (hp : 2 ≤ p) (h : Regular b τ x y) (hd : d+1 < t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced (p^b:ℕ) t d s := by
  obtain ⟨r,a,c,hr⟩ := finite_signal h hp (by omega : d < t) s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := h.growth (by omega) (by omega : d < t+1) s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 11*(s+2)*row (t+1) d s / (s+12) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact global_rank hp h (by omega) hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (11*(s+3)*(t.choose d * Small.B t s) / (s+13)) := by
    intro u hu R hR
    exact global_negative hp h hd hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  rw [← signal_one]
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.bound hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs (s+1)).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => hr.poles ι hs hg hz (.inl ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)

open Polynomial

theorem prog_bound {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (hd : d+1 < t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ) :
    |prog (t+1+s) d g a| ≤ reduced (Fintype.card K) t d s := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact all_mass hp ⟨hi,hu,hv,hn⟩ hd s (by exact_mod_cast hq)
