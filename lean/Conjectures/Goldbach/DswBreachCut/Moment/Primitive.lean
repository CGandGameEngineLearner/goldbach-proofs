import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.DswBreachCut.Moment.Ramanujan
import Conjectures.Goldbach.DswBreachCut.Moment.Weak
import Conjectures.Goldbach.DswBreachCut.Moment.Diagonal

-- SPDX-License-Identifier: Apache-2.0
-- Source by jj0826, revision fd8f59286b. Adapted below with renamed namespaces
-- and consolidated modules for the polynomial fourth moment.
-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PrimitiveWeakFull
namespace BreachPort
section
-- PrimitiveWeakFull
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



set_option maxHeartbeats 600000 in
theorem full_primitive_weak (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (κ ε : ℝ) (hκ : 0<κ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a H r j : ℕ, 0<H → H≤a → a≤n →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (f : Polynomial K→ℂ) (b : K→ℂ), (∀ v, ‖f v‖≤1) → (∀ z, ‖b z‖≤1) →
    let q : ℝ := Fintype.card K
    DSWMain.K4 ψ f b a H ds r j ≤ q^(ε*(n:ℝ))*
      (1/q^j+1/q^(4*H)+q^r/q^(2*(a+H))) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N0,h0⟩ := Filter.eventually_atTop.mp (exact_split_zero_bound (K:=K) κ ε hκ hε)
  obtain ⟨N1,h1⟩ := weak_offdiag_uniform ψ hadd hnorm hne κ ε hκ hε
  refine ⟨max N0 N1,?_⟩
  intro n hn a H r j hH hHa han ds hd f b hf hb
  let B := Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)
  let W := wt4 (wtA f b H ds)
  let θ : Polynomial K := X^(a-H)
  let P := (Fintype.card K:ℂ)^(4*(a+H)+r)
  let z : ℂ := ∑ x ∈ B.filter (fun x => num4 x=0), W x*kernel ψ r (prodD x) (num4 x)
  let u : ℂ := ∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j),
    W x*kernel ψ r (prodD x) (num4 x)
  have hz : ‖z/P‖ ≤ q^(ε*(n:ℝ))* (q^r/q^(2*(a+H))) := by
    rw [norm_div]
    have hp : ‖P‖=q^(4*(a+H)+r) := by simp [P,q,norm_pow,Complex.norm_natCast]
    rw [hp]
    have H0 := h0 n (le_trans (le_max_left _ _) hn) a H r hHa han ds hd ψ hnorm f b hf hb
    have e : q^(ε*n+(r:ℝ)-2*((a:ℝ)+H))=q^(ε*(n:ℝ))*(q^r/q^(2*(a+H))) := by
      rw [show 2*((a:ℝ)+H)=((2*(a+H):ℕ):ℝ) by push_cast;ring]
      rw [Real.rpow_sub hq, Real.rpow_add hq,Real.rpow_natCast,Real.rpow_natCast]
      ring
    exact H0.trans_eq e
  have hu : ‖u/P‖ ≤ q^(ε*(n:ℝ))*(1/q^j+1/q^(4*H)) :=
    by
      rw [norm_div]
      have hp : ‖P‖=q^(4*(a+H)+r) := by simp [P,q,norm_pow,Complex.norm_natCast]
      rw [hp]
      exact h1 n (le_trans (le_max_right _ _) hn) a H r j hH hHa han ds hd
        (wt4 (wtA f b H ds)) (weight_abs f b H ds hf hb)
  have e : (DSWMain.K4 ψ f b a H ds r j:ℂ)=(z+u)/P := exact_split ψ hadd hnorm hne f b a H r j ds
  have ne := congrArg norm e
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DSWMain.K4_nonneg ..),add_div] at ne
  calc
    _ = ‖z/P+u/P‖ := ne
    _ ≤ ‖z/P‖+‖u/P‖ := norm_add_le _ _
    _ ≤ _ := by change _ ≤ q^(ε*(n:ℝ))*_;rw [mul_add];linarith only [hz,hu]

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakBootstrap
namespace BreachPort
section
-- WeakBootstrap
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak
lemma three_point (q v t z : ℝ) (hq : 1<q) (a H r j : ℕ)
    (htj : t≤j) (ht4 : t≤4*(H:ℝ)) (htr : t≤2*((a:ℝ)+H)-r)
    (h : z ≤ q^v * (1/q^j + 1/q^(4*H) + q^r/q^(2*(a+H)))) :
    z ≤ 3*q^(v-t) := by
  have hp : 0<q := by linarith
  have e1 (k : ℕ) : 1/q^k=q^(-(k:ℝ)) := by rw [Real.rpow_neg hp.le,Real.rpow_natCast,one_div]
  have e2 : q^r / q^(2*(a+H)) = q^((r:ℝ)-2*((a:ℝ)+H)) := by
    rw [Real.rpow_sub hp,Real.rpow_natCast,show 2*((a:ℝ)+H) = ((2*(a+H):ℕ):ℝ) by push_cast;ring,Real.rpow_natCast]
  have a1 : 1/q^j≤q^(-t) := e1 j ▸ Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  have a2 : 1/q^(4*H)≤q^(-t) := by rw [e1];apply Real.rpow_le_rpow_of_exponent_le hq.le;push_cast;linarith
  have a3 : q^r/q^(2*(a+H))≤q^(-t) := e2 ▸ Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  calc _ ≤ _ := h
       _ ≤ q^v*(q^(-t)+q^(-t)+q^(-t)) := by gcongr
       _ = 3*(q^v*q^(-t)) := by ring
       _ = _ := by rw [←Real.rpow_add hp];congr 2

lemma linear_cost (q δ : ℝ) (hq : 1<q) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, 3 * ((4*n+1:ℕ):ℝ) ≤ q^(δ*(n:ℝ)) := by
  let b := δ*Real.log q
  have hb : 0<b := mul_pos hδ (Real.log_pos hq)
  have h := ((isLittleO_pow_exp_pos_mul_atTop 1 hb).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show (0:ℝ)<1/15 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  have h' : (n:ℝ)≤1/15*Real.exp (b*(n:ℝ)) := by simpa [Function.comp_apply] using h
  have hz : (1:ℝ)≤n := by exact_mod_cast hn
  have hqpos : 0<q := by linarith
  rw [Real.rpow_def_of_pos hqpos]
  have eb : Real.log q*(δ*(n:ℝ))=b*n := by dsimp[b]; ring
  rw [eb]
  push_cast
  linarith

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem terminal_interval_of_weak (ψ : K→ℂ) (f : Polynomial K→ℂ) (b : K→ℂ)
    (a H n j : ℕ) (ds : Multiset ℕ) (v t : ℝ) (I : Finset ℕ)
    (hI : I ⊆ range (4*n+1)) (htj : t≤j) (ht4 : t≤4*(H:ℝ))
    (htr : ∀ r ∈ I, t≤2*((a:ℝ)+H)-r)
    (hweak : ∀ r∈I, DSWMain.K4 ψ f b a H ds r j ≤ (Fintype.card K:ℝ)^v*
      (1/(Fintype.card K:ℝ)^j+1/(Fintype.card K:ℝ)^(4*H)+(Fintype.card K:ℝ)^r/(Fintype.card K:ℝ)^(2*(a+H)))) :
    (∑ r ∈ I, DSWMain.K4 ψ f b a H ds r j) ≤ (3*((4*n+1:ℕ):ℝ))*(Fintype.card K:ℝ)^(v-t) := by
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  calc _ ≤ ∑ _r ∈ I, 3*q^(v-t) := sum_le_sum (fun r hr => three_point q v t _ hq a H r j htj ht4 (htr r hr) (hweak r hr))
       _ = I.card*(3*q^(v-t)) := by simp
       _ ≤ (4*n+1:ℕ)*(3*q^(v-t)) := by
          gcongr
          exact (card_le_card hI).trans_eq (card_range _)
       _ = _ := by ring

lemma tau_le_j_large_r (a H r j : ℕ) (hr : 2*(a+H)≤r) :
    min (4*(H:ℝ)) (min (2*((a:ℝ)+H)-r) (max 0 ((r:ℝ)+H-a+j))) ≤ j := by
  have z : 2*((a:ℝ)+H)≤r := by exact_mod_cast hr
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))

lemma tau_le_j_zero_r (a H j : ℕ) (hh : H≤a) :
    min (4*(H:ℝ)) (min (2*((a:ℝ)+H)) (max 0 ((H:ℝ)-a+j))) ≤ j := by
  have h : (H:ℝ)≤a := by exact_mod_cast hh
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (max_le (by positivity) (by linarith)))

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakBootstrapActual
namespace BreachPort
section
-- WeakBootstrapActual
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def tauR (a H r j : ℕ) : ℝ :=
  min (4*(H:ℝ)) (min (2*((a:ℝ)+H)-r) (max 0 ((r:ℝ)+H-a+j)))





theorem actual_weak_terminal (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (κ ε : ℝ) (hκ : 0<κ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a H : ℕ, 0<H → H≤a → a≤n →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (f : Polynomial K→ℂ) (b : K→ℂ), (∀ p, ‖f p‖≤1) → (∀ z, ‖b z‖≤1) →
    let q : ℝ := Fintype.card K
    let S := DSWMain.K4 ψ f b a H ds
    (∀ r j : ℕ, ∀ t : ℝ, t≤j → t≤4*(H:ℝ) → t≤2*((a:ℝ)+H)-r →
       S r j ≤ q^(ε*(n:ℝ)-t)) ∧
    (∀ j : ℕ, ∀ t : ℝ, ∀ I : Finset ℕ, I ⊆ range (4*n+1) → t≤j → t≤4*(H:ℝ) →
       (∀ r ∈ I, t≤2*((a:ℝ)+H)-r) → ∑ r ∈ I, S r j ≤ q^(ε*(n:ℝ)-t)) ∧
    (∀ r j : ℕ, (r=0 ∨ 2*(a+H)≤r ∨ tauR a H r j≤j) → S r j≤q^(ε*(n:ℝ)-tauR a H r j)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hε' : 0<ε/2 := by positivity
  obtain ⟨N,hN⟩ := full_primitive_weak ψ hadd hnorm hne κ (ε/2) hκ hε'
  obtain ⟨N',hN'⟩ := eventually_atTop.mp (linear_cost q (ε/2) hq hε')
  refine ⟨max N N',?_⟩
  intro n hn a H hH hHa han ds hd f b hf hb
  dsimp only
  let v := ε/2*(n:ℝ)
  have hl (r j : ℕ) := hN n ((le_max_left ..).trans hn) a H r j hH hHa han ds hd f b hf hb
  have hc := hN' n ((le_max_right ..).trans hn)
  have h3 : (3:ℝ)≤q^v := by
    refine (le_trans ?_ hc)
    norm_num
  have hp : 0<q := by linarith
  have eq (t : ℝ) : q^v*q^(v-t) = q^(ε*(n:ℝ)-t) := by
    rw [←Real.rpow_add hp]; dsimp[v];congr 1;ring
  have point (r j : ℕ) (t : ℝ) (hj : t≤j) (hh : t≤4*(H:ℝ)) (hr : t≤2*((a:ℝ)+H)-r) :
       DSWMain.K4 ψ f b a H ds r j ≤ q^(ε*(n:ℝ)-t) := by
    refine (three_point q v t _ hq a H r j hj hh hr (hl r j)).trans ?_
    rw [←eq];gcongr
  refine ⟨point,?_,?_⟩
  · intro j t I hI htj ht4 htr
    have h := terminal_interval_of_weak ψ f b a H n j ds v t I hI htj ht4 htr (fun r _ => hl r j)
    exact h.trans ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.le _)).trans_eq (eq t))
  · intro r j hcase
    apply point
    · rcases hcase with rfl|hr|ht
      · simpa [tauR] using tau_le_j_zero_r a H j hHa
      · exact tau_le_j_large_r a H r j hr
      · exact ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.StrongAssembly
namespace BreachPort
section
-- StrongData
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def tauN (a H r j : ℕ) := min (4*H) (min (2*(a+H)-r) (r+H+j-a))
def win (a H t j : ℕ) : Finset ℕ := Icc (a-H+t-j) (2*(a+H)-t)
structure Datum (K : Type) [Field K] (κ : ℝ) (n : ℕ) where
  a : ℕ
  H : ℕ
  r : ℕ
  j : ℕ
  ds : Multiset ℕ
  f : K[X] → ℂ
  b : K → ℂ
  hH : 0 < H
  hHa : H ≤ a
  han : a ≤ n
  hr : 0 < r
  hr' : r ≤ 2*(a+H)
  hd : ∀ d∈ds, κ*(n:ℝ) < (d:ℝ)
  hf : ∀ p, ‖f p‖ ≤ 1
  hb : ∀ z, ‖b z‖ ≤ 1
def scaled (ψ : K→ℂ) (η : ℝ) {κ : ℝ} {n : ℕ} (D : Datum K κ n) : ℝ :=
  (Fintype.card K:ℝ)^((1-η)*(tauN D.a D.H D.r D.j:ℝ)) *
    DSWMain.K4 ψ D.f D.b D.a D.H D.ds D.r D.j
def values (ψ : K→ℂ) (κ η : ℝ) (n : ℕ) : Set ℝ :=
  insert 1 (Set.range (fun D : Datum K κ n => scaled ψ η D))
def Mstar (ψ : K→ℂ) (κ η : ℝ) (n : ℕ) : ℝ := sSup (values ψ κ η n)
def ShellBound (p : DSWSharedReal.Quad K→Prop) (ψ : K→ℂ) (κ : ℝ) : Prop :=
  ∀ η : ℝ, 0<η → η<1 → ∀ δ : ℝ, 0<δ → ∃ N : ℕ, ∀ n≥N, ∀ D : Datum K κ n,
  let t := tauN D.a D.H D.r D.j
  D.j<t → ∀ j : ℕ, D.j≤j → j<t →
    (Fintype.card K:ℝ)^((1-η)*(t:ℝ)) *
      DSWSharedReal.shell p ψ D.f D.b D.a D.H D.ds (win D.a D.H t j) j ≤
    (Fintype.card K:ℝ)^(δ*(n:ℝ))*
      (1 + Real.sqrt (Mstar ψ κ η n) + (Fintype.card K:ℝ)^(-(η*κ/2)*(n:ℝ))*Mstar ψ κ η n)

theorem tauN_cast (a H r j : ℕ) (hr : r≤2*(a+H)) :
    (tauN a H r j:ℝ) = DSWWeak.tauR a H r j := by
  unfold tauN DSWWeak.tauR
  rw [Nat.cast_min,Nat.cast_min,Nat.cast_sub hr]
  push_cast
  by_cases h:a ≤ r+H+j
  · rw [Nat.cast_sub h]
    push_cast
    have h' : (a:ℝ) ≤ r+H+j := by exact_mod_cast h
    rw [max_eq_right (by linarith : (0:ℝ)≤r+H-a+j)]
    congr 2 <;> ring
  · rw [Nat.sub_eq_zero_of_le (by omega : r+H+j≤a),Nat.cast_zero]
    have h' : (r:ℝ)+H+j≤a := by exact_mod_cast (show r+H+j≤a by omega)
    rw [max_eq_left (by linarith : (r:ℝ)+H-a+j≤0)]

theorem values_bdd (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1)
    (κ η : ℝ) (hκ : 0<κ) (hη:0<η) (hη':η<1) :
    ∃ N : ℕ, ∀ n≥N, BddAbove (values ψ κ η n) := by
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  obtain ⟨N,hN⟩ := DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ 1 hκ zero_lt_one
  refine ⟨N,fun n hn => ⟨q^((4:ℝ)*(n:ℝ))*q^(n:ℝ),?_⟩⟩
  intro x hx
  rcases (Set.mem_insert_iff.mp hx) with rfl|⟨D,rfl⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq.le (by positivity)) (Real.one_le_rpow hq.le (by positivity))
  · have ht := (hN n hn D.a D.H D.hH D.hHa D.han D.ds D.hd D.f D.b D.hf D.hb).1 D.r D.j 0 (by positivity) (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast D.hr'))
    have hd : tauN D.a D.H D.r D.j ≤ 4*n :=
      (min_le_left _ _).trans (Nat.mul_le_mul_left 4 (D.hHa.trans D.han))
    have hd' : (tauN D.a D.H D.r D.j:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hd
    unfold scaled
    apply mul_le_mul _ _ (DSWMain.K4_nonneg ..) (Real.rpow_nonneg (by exact hq.le.trans' zero_le_one) _)
    · exact Real.rpow_le_rpow_of_exponent_le hq.le (le_trans (mul_le_of_le_one_left (by positivity) (by linarith)) hd')
    · simpa only [one_mul,sub_zero] using ht

theorem scaled_le_M {ψ : K→ℂ} {κ η : ℝ} {n : ℕ} (hb : BddAbove (values ψ κ η n)) (D : Datum K κ n) :
    scaled ψ η D ≤ Mstar ψ κ η n :=
  le_csSup hb (Set.mem_insert_of_mem _ ⟨D,rfl⟩)
theorem one_le_M {ψ : K→ℂ} {κ η : ℝ} {n : ℕ} (hb : BddAbove (values ψ κ η n)) :
    1 ≤ Mstar ψ κ η n := le_csSup hb (Set.mem_insert _ _)
end DSWStrong
end
end
section
-- StrongTelescope
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem pointwise_from_shells (ψ : K→ℂ) {κ η δ : ℝ} {n : ℕ}
    (D : Datum K κ n) (hη : 0<η)
    (hbdd : BddAbove (values ψ κ η n))
    (weak1 : ∀ r j : ℕ, ∀ t : ℝ, t≤j → t≤4*(D.H:ℝ) → t≤2*((D.a:ℝ)+D.H)-r →
        DSWMain.K4 ψ D.f D.b D.a D.H D.ds r j ≤ (Fintype.card K:ℝ)^(δ*n-t))
    (weak2 : ∀ j : ℕ, ∀ t : ℝ, ∀ I : Finset ℕ, I ⊆ range (4*n+1) → t≤j → t≤4*(D.H:ℝ) →
        (∀ r ∈ I, t≤2*((D.a:ℝ)+D.H)-r) →
        ∑ r ∈ I, DSWMain.K4 ψ D.f D.b D.a D.H D.ds r j ≤ (Fintype.card K:ℝ)^(δ*n-t))
    (hs : let t := tauN D.a D.H D.r D.j
          let q : ℝ := Fintype.card K
          let m := Mstar ψ κ η n
          ∀ p ∈ ({(fun x : DSWSharedReal.Quad K => ¬DSWSharedReal.pairwise x), DSWSharedReal.pairwise} : Finset _),
          D.j<t → ∀ j : ℕ, D.j≤j → j<t →
          q^((1-η)*(t:ℝ)) * DSWSharedReal.shell p ψ D.f D.b D.a D.H D.ds (win D.a D.H t j) j
          ≤ q^(δ*n)*(1+Real.sqrt m+q^(-(η*κ/2)*(n:ℝ))*m)) :
    scaled ψ η D ≤ (1+8*(n:ℝ))*
      ((Fintype.card K:ℝ)^(δ*n)*(1+Real.sqrt (Mstar ψ κ η n)
        +(Fintype.card K:ℝ)^(-(η*κ/2)*n)*Mstar ψ κ η n)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hqp : 0<q := by linarith
  let t := tauN D.a D.H D.r D.j
  let s := q^((1-η)*(t:ℝ))
  let m := Mstar ψ κ η n
  let E := q^(δ*n)*(1+Real.sqrt m+q^(-(η*κ/2)*(n:ℝ))*m)
  let F := DSWMain.K4 ψ D.f D.b D.a D.H D.ds
  change s*F D.r D.j ≤ (1+8*(n:ℝ))*E
  have hsp : 0 ≤ s := Real.rpow_nonneg hqp.le _
  have hm : 0≤ m := zero_le_one.trans (one_le_M hbdd)
  have oneX : 1≤1+Real.sqrt m+q^(-(η*κ/2)*(n:ℝ))*m := by
    have := mul_nonneg (Real.rpow_nonneg hqp.le (-(η*κ/2)*(n:ℝ))) hm
    linarith [Real.sqrt_nonneg m]
  have hE : q^(δ*n)≤E := le_mul_of_one_le_right (Real.rpow_nonneg hqp.le _) oneX
  have En : 0≤E := (Real.rpow_nonneg hqp.le _).trans hE
  have h4 : t≤4*D.H := min_le_left _ _
  have h2 : t≤2*(D.a+D.H)-D.r := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : t≤D.r+D.H+D.j-D.a := (min_le_right _ _).trans (min_le_right _ _)
  have hR := D.hr'
  have hHa := D.hHa
  have han := D.han
  have ht4:(t:ℝ)≤4*(D.H:ℝ) := by exact_mod_cast h4
  have t2 : t+D.r ≤ 2*(D.a+D.H) := by omega
  have ht2 : (t:ℝ) ≤ 2*((D.a:ℝ)+D.H)-D.r := by
    have : (t:ℝ)+D.r ≤ 2*((D.a:ℝ)+D.H) := by exact_mod_cast t2
    linarith
  have hEnd : s*q^(δ*n-(t:ℝ)) ≤ E := by
    unfold s
    rw [←Real.rpow_add hqp]
    refine (Real.rpow_le_rpow_of_exponent_le hq.le ?_).trans hE
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg t : (0:ℝ)≤t)]
  by_cases near:t≤D.j
  · exact (mul_le_mul_of_nonneg_left (weak1 D.r D.j t (by exact_mod_cast near) ht4 ht2) hsp).trans
        (hEnd.trans (le_mul_of_one_le_left En (by exact le_add_of_nonneg_right (by positivity))))
  · have hj : D.j<t := by omega
    let I := win D.a D.H t
    have hr : D.r∈I D.j := by
      apply mem_Icc.mpr
      constructor <;> omega
    have nested : ∀ k<t-D.j, I (D.j+k) ⊆ I (D.j+(k+1)) := by
      intro k _ r h
      obtain ⟨h1,h2'⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨by omega,h2'⟩
    have winSub : I t ⊆ range (4*n+1) := by
      intro r h
      have := (mem_Icc.mp h).2
      apply mem_range.mpr;omega
    have winEnd : ∀r∈I t,(t:ℝ)≤2*((D.a:ℝ)+D.H)-r := by
      intro r h
      have := (mem_Icc.mp h).2
      have hsum : t+r ≤ 2*(D.a+D.H) := by omega
      have : (t:ℝ)+r≤2*((D.a:ℝ)+D.H) := by exact_mod_cast hsum
      linarith
    have localE (p : DSWSharedReal.Quad K→Prop)
        (hp:p∈({(fun x : DSWSharedReal.Quad K=>¬DSWSharedReal.pairwise x),DSWSharedReal.pairwise}:Finset _))
        (k:ℕ) (hk:k<t-D.j) :
        s*DSWSharedReal.shell p ψ D.f D.b D.a D.H D.ds (I (D.j+k)) (D.j+k)≤E :=
      hs p hp hj (D.j+k) (by omega) (by omega)
    have step (k:ℕ) (hk:k<t-D.j) :
        ∑ r ∈ I (D.j+k), (s*F r (D.j+k)-s*F r (D.j+(k+1))) ≤ 2*E := by
      simp_rw [←mul_sub]
      rw [←Finset.mul_sum,show D.j+(k+1)=(D.j+k)+1 by omega]
      unfold F
      rw [DSWSharedReal.shell_split, mul_add]
      simpa only [two_mul] using add_le_add
        (localE (fun x => ¬DSWSharedReal.pairwise x) (by simp) k hk)
        (localE DSWSharedReal.pairwise (by simp) k hk)
    have H := DSWMain.moving_terminal (fun r j=>s*F r j)
        (fun r j=>mul_nonneg hsp (DSWMain.K4_nonneg ..)) I D.j (t-D.j) D.r hr nested
        (fun _=>2*E) step
    rw [show D.j+(t-D.j)=t by omega,←Finset.mul_sum] at H
    have he := (mul_le_mul_of_nonneg_left (weak2 t t (I t) winSub le_rfl ht4 winEnd) hsp).trans hEnd
    have hnsteps : t-D.j ≤ 4*n := by omega
    have hns : ((t-D.j:ℕ):ℝ)≤4*(n:ℝ) := by exact_mod_cast hnsteps
    refine (H.trans (add_le_add he le_rfl)).trans ?_
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hns En]
end DSWStrong
end
end
section
-- StrongSup
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem Mstar_from_shells (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1)
    (κ η δ : ℝ) (hκ : 0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ) (hgap:2*δ<η*κ/2)
    (hshared : ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ)
    (hcop : ShellBound DSWSharedReal.pairwise ψ κ) :
    ∀ᶠ n : ℕ in atTop, Mstar ψ κ η n ≤ (Fintype.card K:ℝ)^((5*δ)*(n:ℝ)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0<q := zero_lt_one.trans hq
  obtain ⟨B,hB⟩ := values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨U,hU⟩ := DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ δ hκ hδ
  obtain ⟨S,hS⟩ := hshared η hη hη' δ hδ
  obtain ⟨T,hT⟩ := hcop η hη hη' δ hδ
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop U,eventually_ge_atTop S,eventually_ge_atTop T,
      DSWWeak.linear_cost q δ hq hδ, DSWWeak.linear_cost q (η*κ/2-2*δ) hq (sub_pos.mpr hgap),
      eventually_ge_atTop (1:ℕ)] with n hb hu hs ht hc hg hn
  let M := Mstar ψ κ η n
  let C := q^((2*δ)*(n:ℝ))
  let u := q^(-(η*κ/2)*(n:ℝ))
  let Z := 1+Real.sqrt M+u*M
  have hM : 1≤M := one_le_M (hB n hb)
  have hm : 0≤M := zero_le_one.trans hM
  have hC : 1≤C := Real.one_le_rpow hq.le (by positivity)
  have hu0 : 0≤u := Real.rpow_nonneg hp.le _
  have hZ : 1≤Z := by
    dsimp[Z]; linarith [Real.sqrt_nonneg M,mul_nonneg hu0 hm]
  have cost : (1+8*(n:ℝ))≤q^(δ*n) := by push_cast at hc;linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hSup : M ≤ C*Z := by
    apply csSup_le (Set.insert_nonempty _ _)
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|⟨D,rfl⟩
    · exact one_le_mul_of_one_le_of_one_le hC hZ
    · have hw := hU n hu D.a D.H D.hH D.hHa D.han D.ds D.hd D.f D.b D.hf D.hb
      have hL := pointwise_from_shells ψ D hη (hB n hb) hw.1 hw.2.1 (by
        intro t q0 m p hmem
        simp only [mem_insert,mem_singleton] at hmem
        rcases hmem with rfl|rfl
        · exact hS n hs D
        · exact hT n ht D)
      change scaled ψ η D ≤ (1+8*(n:ℝ))*(q^(δ*n)*Z) at hL
      refine hL.trans ?_
      calc (1+8*(n:ℝ))*(q^(δ*n)*Z) ≤ q^(δ*n)*(q^(δ*n)*Z) :=
              mul_le_mul_of_nonneg_right cost (mul_nonneg (Real.rpow_nonneg hp.le _) (zero_le_one.trans hZ))
           _ = C*Z := by rw [←mul_assoc,←Real.rpow_add hp]; unfold C;congr 2;ring
  have hsmall : C*u≤1/2 := by
    unfold C u
    rw [←Real.rpow_add hp,show (2*δ)*(n:ℝ)+(-(η*κ/2))*n = -((η*κ/2-2*δ)*n) by ring,
      Real.rpow_neg hp.le,inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) (by norm_num : (0:ℝ)<2)).mpr
    push_cast at hg
    linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hfin := Score5DSW.bootstrap_absorb M C u hm hC hsmall hSup
  have h9 : (9:ℝ)≤q^(δ*n) := by
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    push_cast at hc
    linarith
  refine hfin.trans ((mul_le_mul_of_nonneg_right h9 (sq_nonneg C)).trans_eq ?_)
  unfold C
  rw [pow_two,←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1;ring
end DSWStrong
end
end
section
-- StrongFinal
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem strong_from_two_shell_bounds (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ : ℝ) (hκ : 0<κ)
    (hshared : ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ)
    (hcop : ShellBound DSWSharedReal.pairwise ψ κ) :
    ∀ ε:ℝ, 0<ε → ∃N:ℕ, ∀ n≥N, ∀ a H r j:ℕ, 0<H→H≤a→a≤n→0<r→
    ∀ ds:Multiset ℕ,(∀d∈ds,κ*(n:ℝ)<(d:ℝ))→∀ (f:K[X]→ℂ) (b:K→ℂ),
    (∀p,‖f p‖≤1)→(∀v,‖b v‖≤1)→
    DSWMain.K4 ψ f b a H ds r j ≤ (Fintype.card K:ℝ)^(ε*(n:ℝ)-DSWWeak.tauR a H r j) := by
  intro ε he
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0<q := zero_lt_one.trans hq
  let η := min (1/2 : ℝ) (ε/16)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have heta1 : η<1 := (min_le_left _ _).trans_lt (by norm_num)
  have heta2 : η≤ε/16 := min_le_right _ _
  let δ := min (ε/24) (η*κ/16)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hd1 : δ≤ε/24 := min_le_left _ _
  have hd2 : δ≤η*κ/16 := min_le_right _ _
  have hgap : 2*δ<η*κ/2 := by linarith [mul_pos hη hκ]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Mstar_from_shells ψ hadd hnorm hne κ η δ hκ hη heta1 hδ hgap hshared hcop)
  obtain ⟨B,hB⟩ := values_bdd ψ hadd hnorm hne κ η hκ hη heta1
  obtain ⟨U,hU⟩ := DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ ε hκ he
  refine ⟨max N (max B U),?_⟩
  intro n hn a H r j hH hHa han hr ds hd f b hf hb
  have hn1 : N≤n := (le_max_left ..).trans hn
  have hn2 : B≤n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hn3 : U≤n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  by_cases hr' : r≤2*(a+H)
  · let D : Datum K κ n := ⟨a,H,r,j,ds,f,b,hH,hHa,han,hr,hr',hd,hf,hb⟩
    let t := tauN a H r j
    have hc := (scaled_le_M (hB n hn2) D).trans (hN n hn1)
    change q^((1-η)*(t:ℝ))*DSWMain.K4 ψ f b a H ds r j ≤ q^((5*δ)*(n:ℝ)) at hc
    rw [←tauN_cast a H r j hr']
    change DSWMain.K4 ψ f b a H ds r j ≤ q^(ε*(n:ℝ)-(t:ℝ))
    apply (le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp ((1-η)*(t:ℝ))))
    refine hc.trans ?_
    rw [←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have ht : t≤4*n := (min_le_left _ _).trans (Nat.mul_le_mul_left 4 (hHa.trans han))
    have ht' : (t:ℝ)≤4*(n:ℝ) := by exact_mod_cast ht
    have hparam : 5*δ+4*η≤ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hparam (Nat.cast_nonneg n : (0:ℝ)≤n),
        mul_le_mul_of_nonneg_left ht' hη.le]
  · exact (hU n hn3 a H hH hHa han ds hd f b hf hb).2.2 r j (Or.inr (Or.inl (by omega)))

theorem raw_claim_from_two_shell_bounds (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ : ℝ) (hκ : 0<κ)
    (hshared : ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ)
    (hcop : ShellBound DSWSharedReal.pairwise ψ κ) :
    Seat6Conclude.claim false ψ κ := by
  apply Seat6Conclude.claim_of_primitive
  intro ε hε
  obtain ⟨N,hN⟩ := strong_from_two_shell_bounds ψ hadd hnorm hne κ hκ hshared hcop ε hε
  refine ⟨N,?_⟩
  intro n hn a H r j hH hHa han hr ds hd f b hf hb
  have hw := hN n hn a H r j hH hHa han hr ds hd f b hf hb
  have row (u c w:K[X]) := Seat6FrozenRows.work_eq_official true ψ f b a H r ds u c w
  simp only [ite_true] at row
  simpa only [DSWMain.K4,row,Seat6Conclude.mass,Seat6GcdRow.saving,DSWWeak.tauR] using hw

def AllShell (shared : Bool) : Prop :=
  ∀ (K:Type) [Field K] [Fintype K] [DecidableEq K], ∀ψ:K→ℂ,
    (∀ x y, ψ (x+y)=ψ x*ψ y)→ (∀ x, ‖ψ x‖=1)→(∃x,ψ x≠1)→Odd (Fintype.card K)→
    ∀κ:ℝ, 0<κ → κ<1/10 →
      ShellBound (fun x=>if shared then ¬DSWSharedReal.pairwise x else DSWSharedReal.pairwise x) ψ κ

set_option maxHeartbeats 2000000 in
theorem frozen_from_two_shell_bounds (hs:AllShell true) (hc:AllShell false) : Seat6DSW.ExactOriginal := by
  intro K ff ft
  dsimp only
  intro ψ hsum hnorm hchar hodd κ ε hκ hκ' he
  classical
  letI : DecidableEq K := Classical.decEq K
  have h1 := hs K ψ hsum hnorm hchar hodd κ hκ hκ'
  have h2 := hc K ψ hsum hnorm hchar hodd κ hκ hκ'
  simp only [ite_true,Bool.false_eq_true,ite_false] at h1 h2
  obtain ⟨N,hN⟩ := raw_claim_from_two_shell_bounds ψ hsum hnorm hchar κ hκ h1 h2 ε he
  refine ⟨N,?_⟩
  intro n hn a H r j hh hha han hr ds hds f b hf hb
  have hout := hN n hn a H r j hh hha han hr ds hds f b hf hb
  simp only [Seat6Conclude.mass,Seat6FrozenRows.official,Bool.false_eq_true,false_implies,
    Seat6PrimitiveRow.dt,Seat6PrimitiveRow.W,Mi.V,Mi.M,Mi.E,Seat6GcdRow.saving,
    Finset.filter_true] at hout
  convert! hout using 14 <;> first | rfl | apply Subsingleton.elim
end DSWStrong
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ChildBudget3
namespace BreachPort
section
-- ChildBudget3
open Finset Polynomial DSWWeak
open scoped Classical
noncomputable section
namespace DSWStrong
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]

theorem child_budget (ψ:K→ℂ) (hadd:∀x y,ψ (x+y)=ψ x*ψ y)
    (hnorm:∀x,‖ψ x‖=1) (hne:∃x,ψ x≠1) {κ η δ:ℝ}
    (hκ:0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ) :
    ∃ N:ℕ, ∀ n≥N, ∀ D:Datum K κ n, ∀ j i h l e:ℕ,
    let t:=tauN D.a D.H D.r D.j
    let L:=D.a-D.H+t-j
    D.j≤j → j<t → κ*(n:ℝ)≤(i:ℝ) → l∈Ico (L-i) (L+i) → h≤l →
    ∀ F:K[X]→ℂ, (∀p,‖F p‖≤1) →
    let q:ℝ:=Fintype.card K
    q^((1-η)*(t:ℝ))*(DSWMain.K4 ψ F D.b D.a D.H D.ds (l-h) (j+e)/q^(i+h)) ≤
      q^(δ*(n:ℝ)) + q^(-η*κ*(n:ℝ))*Mstar ψ κ η n := by
  classical
  obtain ⟨N₁,h₁⟩:=values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨N₂,h₂⟩:=actual_weak_terminal ψ hadd hnorm hne κ δ hκ hδ
  refine ⟨max N₁ N₂,?_⟩
  intro n hn D j i h l e t L hj hlt hi hl hh F hF q
  have hb:=h₁ n ((le_max_left ..).trans hn)
  have hM:0≤Mstar ψ κ η n:= (one_le_M hb).trans' zero_le_one
  have hq:1<q:=by dsimp [q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hqp:=zero_lt_one.trans hq
  have hr:=D.hr'
  have hHa:=D.hHa
  have h4:t≤4*D.H := min_le_left _ _
  have hupper:t≤2*(D.a+D.H)-D.r := (min_le_right _ _).trans (min_le_left _ _)
  have hlow:t≤D.r+D.H+D.j-D.a := (min_le_right _ _).trans (min_le_right _ _)
  have hl' := mem_Ico.mp hl
  have hLB:L+t≤2*(D.a+D.H) := by dsimp [L];omega
  have hto : t ≤ (l-h)+D.H+(j+e)-D.a + (i+h) := by dsimp [L] at hl';omega
  have hmid : t+(l-h)≤2*(D.a+D.H)+(i+h) := by omega
  have hpos : 0≤q^(-η*κ*(n:ℝ))*Mstar ψ κ η n := mul_nonneg (Real.rpow_nonneg hqp.le _) hM
  by_cases cond : 0<l-h ∧ l-h≤2*(D.a+D.H)
  · let C:Datum K κ n:={D with r:=l-h,j:=j+e,f:=F,hr:=cond.1,hr':=cond.2,hf:=hF}
    have hchild:t≤tauN D.a D.H (l-h) (j+e)+(i+h) := by
      unfold tauN;omega
    have hh' : (t:ℝ)-(i:ℝ)-h ≤ (tauN D.a D.H (l-h) (j+e):ℝ) := by
      have h0:(t:ℝ)≤(tauN D.a D.H (l-h) (j+e):ℝ)+((i:ℝ)+h):=by exact_mod_cast hchild
      linarith
    exact (Score5Descend.shrink i h hq hη.le hη'.le hi hh' (DSWMain.K4_nonneg ..) hM (scaled_le_M hb C)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hqp.le _))
  · let t':ℝ:=(t:ℝ)-i-h
    have htj:t≤j+e+(i+h) := by
      dsimp [L] at hl';omega
    have hj':t'≤(j+e:ℕ) := by
      have h0:(t:ℝ)≤((j:ℝ)+e)+(i+h):=by exact_mod_cast htj
      dsimp [t'];push_cast;linarith
    have hh4:t'≤4*(D.H:ℝ) := by
      have h0:(t:ℝ)≤4*(D.H:ℝ):=by exact_mod_cast h4
      dsimp [t'];linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) h]
    have hhR:t'≤2*((D.a:ℝ)+D.H)-(l-h:ℕ) := by
      have h0:(t:ℝ)+(l-h:ℕ)≤2*((D.a:ℝ)+D.H)+(i+h):=by exact_mod_cast hmid
      dsimp [t'];linarith
    have ht := (h₂ n ((le_max_right ..).trans hn) D.a D.H D.hH D.hHa D.han D.ds D.hd
      F D.b hF D.hb).1 (l-h) (j+e) t' hj' hh4 hhR
    have hd:0<q^(i+h):=pow_pos hqp _
    apply le_trans _ (le_add_of_nonneg_right hpos)
    calc
      _ ≤ q^((1-η)*(t:ℝ))*(q^(δ*(n:ℝ)-t')/q^(i+h)) := by gcongr
      _ = q^((1-η)*(t:ℝ)+(δ*(n:ℝ)-t')-((i:ℝ)+h)) := by
        rw [← Nat.cast_add,← Real.rpow_natCast q (i+h),← Real.rpow_sub hqp,← Real.rpow_add hqp]
        congr 1;ring
      _ ≤ q^(δ*(n:ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        dsimp[t'];nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α:=ℝ) t)]
end DSWStrong
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MixedK4
namespace BreachPort
section
-- MixedK4
open Finset Polynomial
noncomputable section
namespace Seat6Mixed
open scoped Classical
theorem four_mixed {Ω : Type*} (S : Finset Ω) (f₀ f₁ f₂ f₃ : Ω → ℂ) (T : ℝ)
    (hT : 0≤T) (h₀ : ∑ x∈S, ‖f₀ x‖^4 ≤ T) (h₁ : ∑ x∈S, ‖f₁ x‖^4 ≤ T)
    (h₂ : ∑ x∈S, ‖f₂ x‖^4 ≤ T) (h₃ : ∑ x∈S, ‖f₃ x‖^4 ≤ T) :
    ‖∑ x∈S, f₀ x * f₁ x * star (f₂ x * f₃ x)‖ ≤ T := by
  classical
  have h := Score4DSW.four_row S ({()} : Finset Unit) (fun _ => 1) (fun x _ => f₀ x) (fun x _ => f₁ x)
      f₂ f₃ (by intro; intros; norm_num)
  simp only [Score4DSW.avg,sum_singleton,one_mul,← pow_mul,Nat.reduceMul] at h
  have m₀ : 0 ≤ ∑ x∈S, ‖f₀ x‖^4 := sum_nonneg fun _ _ => by positivity
  have m₁ : 0 ≤ ∑ x∈S, ‖f₁ x‖^4 := sum_nonneg fun _ _ => by positivity
  have m₂ : 0 ≤ ∑ x∈S, ‖f₂ x‖^4 := sum_nonneg fun _ _ => by positivity
  have m₃ : 0 ≤ ∑ x∈S, ‖f₃ x‖^4 := sum_nonneg fun _ _ => by positivity
  have hS := mul_le_mul (mul_le_mul h₀ h₁ m₁ hT) (mul_le_mul h₂ h₃ m₃ hT)
     (mul_nonneg m₂ m₃) (mul_nonneg hT hT)
  have hu : (∑ x∈S, ‖f₀ x‖ * ‖f₁ x‖ * (‖f₂ x‖ * ‖f₃ x‖)) ≤ T := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hT
    exact h.trans (hS.trans_eq (by ring))
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,norm_star] using hu

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Obs (K : Type) [Semiring K] := Polynomial K × Polynomial K × Polynomial K
def valR (ψ:K→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (f:K[X]→ℂ) (x:Obs K) :=
    Seat6ExactRow.prim ψ f b a H r ds x.1 x.2.1 x.2.2
theorem mixedK4 (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ) (f₀ f₁ f₂ f₃ : K[X]→ℂ) (M:ℝ)
    (hm₀ : DSWMain.K4 ψ f₀ b a H ds r j ≤ M) (hm₁ : DSWMain.K4 ψ f₁ b a H ds r j ≤ M)
    (hm₂ : DSWMain.K4 ψ f₂ b a H ds r j ≤ M) (hm₃ : DSWMain.K4 ψ f₃ b a H ds r j ≤ M) :
    let R := valR ψ b a H r ds
    ‖∑ x ∈ Seat6Conclude.sample K r j, R f₀ x * R f₁ x * star (R f₂ x * R f₃ x)‖ /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤ M := by
  intro R
  let D : ℝ := (Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hD : 0<D := by dsimp [D]; positivity
  have hM := (DSWMain.K4_nonneg ψ f₀ b a H ds r j).trans hm₀
  have h (f:K[X]→ℂ) (hf:DSWMain.K4 ψ f b a H ds r j ≤ M) :
      ∑ x ∈ Seat6Conclude.sample K r j, ‖R f x‖^4 ≤ M*D := by
    have hs := (div_le_iff₀ hD).mp hf
    simpa only [Seat6Conclude.sample,sum_product,sum_filter,R,valR] using hs
  apply (div_le_iff₀ hD).mpr
  exact four_mixed _ _ _ _ _ (M*D) (mul_nonneg hM hD.le) (h _ hm₀) (h _ hm₁) (h _ hm₂) (h _ hm₃)
end Seat6Mixed
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.Seat6ScaleMarks
namespace BreachPort
section
-- Seat6ScaleMarks
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Marks
open Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma W_scale (f : K[X] → ℂ) (s : ℂ) (A : K[X]) :
    W (fun P=>s*f P) A = s^(normalizedFactors A).card * W f A := by
  unfold W
  induction normalizedFactors A using Multiset.induction_on with
  | empty => simp
  | cons P T ih => simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,ih];ring
lemma term_scale (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (s:ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w A t : K[X]) :
    term ψ (fun P=>s*f P) b a H r ds u c w A t = s^ds.card * term ψ f b a H r ds u c w A t := by
  classical
  by_cases hd : Squarefree A ∧ dt A=ds
  · have hn : (normalizedFactors A).card = ds.card := by
      simpa only [dt,Multiset.card_map] using congrArg Multiset.card hd.2
    simp only [term,if_pos hd,W_scale,hn];ring
  · simp [term,hd]
theorem prim_scale (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (s:ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) :
    prim ψ (fun P=>s*f P) b a H r ds u c w = s^ds.card * prim ψ f b a H r ds u c w := by
  classical
  simp only [prim,mul_sum]
  apply sum_congr rfl; intro A hA
  apply sum_congr rfl; intro t ht
  by_cases h : IsCoprime t A
  · simp only [if_pos h,term_scale]
  · simp [h]
def marked (C : ℝ) (f g : K[X]→ℂ) (P : K[X]) : ℂ := f P*g P/(C:ℂ)
lemma marked_bound {C : ℝ} (hC : 0<C) (f g : K[X]→ℂ)
    (hf : ∀ P, ‖f P‖≤1) (hg : ∀ P, ‖g P‖≤C) (P : K[X]) : ‖marked C f g P‖≤1 := by
  simp only [marked,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  apply (div_le_iff₀ hC).mpr
  exact mul_le_mul (hf P) (hg P) (norm_nonneg _) zero_le_one
theorem mark_row {C : ℝ} (hC : 0<C) (ψ : K → ℂ) (f g : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) :
    prim ψ (fun P=>f P*g P) b a H r ds u c w = (C:ℂ)^ds.card * prim ψ (marked C f g) b a H r ds u c w := by
  rw [←prim_scale]
  congr 1
  funext P
  have hn : (C:ℂ)≠0 := by exact_mod_cast hC.ne'
  simp only [marked];field_simp
end Seat6Marks
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MixedMarkedK4
namespace BreachPort
section
-- MixedMarkedK4
open Finset Polynomial
noncomputable section
namespace Seat6Mixed
open Seat6Marks
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem signed_markedK4 {C : ℝ} (hC : 0<C) (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (f g : K[X]→ℂ) (hf : ∀P,‖f P‖≤1) (hg : ∀P,‖g P‖≤C) (M:ℝ)
    (hK : ∀F:K[X]→ℂ, (∀P,‖F P‖≤1) → DSWMain.K4 ψ F b a H ds r j ≤ M) :
    let R := valR ψ b a H r ds
    let G := fun P=>f P*g P
    let J := fun P=>f P*star (g P)
    ‖∑ x∈Seat6Conclude.sample K r j, R G x * R G x * star (R J x * R J x)‖ /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤ C^(4*ds.card)*M := by
  intro R G J
  let gs := fun P : K[X] => star (g P)
  let U := marked C f g
  let V := marked C f gs
  have hU := hK U (marked_bound hC f g hf hg)
  have hV := hK V (marked_bound hC f gs hf (by intro P; simpa only [gs,norm_star] using hg P))
  have hh := mixedK4 ψ b a H r j ds U U V V M hU hU hV hV
  let α : ℂ := (C:ℂ)^ds.card
  have hgR (x) : R G x = α * R U x := mark_row hC ψ f g b a H r ds x.1 x.2.1 x.2.2
  have hjR (x) : R J x = α * R V x := mark_row hC ψ f gs b a H r ds x.1 x.2.1 x.2.2
  have hα : star α=α := by simp [α]
  have hprod :
      (∑ x ∈ Seat6Conclude.sample K r j, R G x * R G x * star (R J x * R J x)) =
      α^4 * ∑ x ∈ Seat6Conclude.sample K r j, R U x * R U x * star (R V x * R V x) := by
    rw [mul_sum]; apply sum_congr rfl;intro x hx
    rw [hgR,hjR];simp only [star_mul,hα];ring
  rw [hprod,norm_mul,norm_pow]
  have hnorm : ‖α‖^4 = C^(4*ds.card) := by
    simp only [α,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,←pow_mul,Nat.mul_comm ds.card 4]
  rw [hnorm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hC.le _)
end Seat6Mixed
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ActualMarkedK4
namespace BreachPort
section
-- ActualMarkedK4
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Mixed
open Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem prim_congr_on_degreeType (ψ : K → ℂ) (f₁ f₂ : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) (hf : ∀P : K[X], P.natDegree∈ds → f₁ P=f₂ P) :
    prim ψ f₁ b a H r ds u c w = prim ψ f₂ b a H r ds u c w := by
  classical
  apply sum_congr rfl; intro A hA
  apply sum_congr rfl;intro t ht
  by_cases h : IsCoprime t A
  · simp only [if_pos h]
    by_cases hD : Squarefree A ∧ dt A=ds
    · have hw : W f₁ A=W f₂ A := by
        unfold W;congr 1;apply Multiset.map_congr rfl
        intro P hp
        apply hf P;rw [← hD.2];exact Multiset.mem_map_of_mem _ hp
      simp only [term,if_pos hD,hw]
    · simp [term,hD]
  · simp only [if_neg h]
def clip (ds:Multiset ℕ) (g:K[X]→ℂ) (P:K[X]) : ℂ := if P.natDegree∈ds then g P else 0
theorem actual_signed_markedK4 {C : ℝ} (hC : 0<C) (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (f g : K[X]→ℂ) (hf : ∀P,‖f P‖≤1) (hg : ∀P:K[X], P.natDegree∈ds → ‖g P‖≤C) (M:ℝ)
    (hK : ∀F:K[X]→ℂ, (∀P,‖F P‖≤1) → DSWMain.K4 ψ F b a H ds r j ≤ M) :
    let R := valR ψ b a H r ds
    let G := fun P=>f P*g P
    let J := fun P=>f P*star (g P)
    ‖∑ x∈Seat6Conclude.sample K r j, R G x * R G x * star (R J x * R J x)‖ /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤ C^(4*ds.card)*M := by
  intro R G J
  have hclip (P : K[X]) : ‖clip ds g P‖≤C := by
    by_cases h : P.natDegree∈ds
    · simpa [clip,h] using hg P h
    · simpa [clip,h] using hC.le
  have h := signed_markedK4 hC ψ b a H r j ds f (clip ds g) hf hclip M hK
  have h1 (x : Obs K) : R G x = R (fun P=>f P*clip ds g P) x :=
    prim_congr_on_degreeType ψ _ _ b a H r ds _ _ _ (fun P hp => by simp [G,clip,hp])
  have h2 (x : Obs K) : R J x = R (fun P=>f P*star (clip ds g P)) x :=
    prim_congr_on_degreeType ψ _ _ b a H r ds _ _ _ (fun P hp => by simp [J,clip,hp])
  simp_rw [h1,h2]
  exact h
end Seat6Mixed
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SmoothEuler
namespace BreachPort
section
-- SmoothEuler
open Polynomial Finset UniqueFactorizationMonoid
namespace Score5Euler
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open scoped Classical

def supportSet (S : Finset (Polynomial K)) (k : ℕ) :=
    (Mi.M K k).filter (fun A => ∀ R : Polynomial K, R.Monic → Irreducible R → R ∣ A → R ∈ S)

theorem trueSupport (D : Polynomial K) (hn : D≠0) (k : ℕ) :
   (Mi.M K k).filter (fun A => ∀ R : Polynomial K, Irreducible R → R ∣ A → R ∣ D)
     = supportSet (normalizedFactors D).toFinset k := by
  ext A
  simp only [supportSet,mem_filter,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hn]
  constructor
  · rintro ⟨hA,h⟩
    exact ⟨hA,fun R hR' hR hRA => ⟨hR,hR',h R hR hRA⟩⟩
  · rintro ⟨hA,h⟩
    refine ⟨hA, ?_⟩
    intro R hR hRA
    have hw := h (normalize R) (monic_normalize hR.ne_zero) (irreducible_normalize_iff.mpr hR)
      (normalize_dvd_iff.mpr hRA)
    exact normalize_dvd_iff.mp hw.2.2



theorem euler_step (S : Finset (Polynomial K)) (P : Polynomial K)
    (hp : P.Monic) (hir : Irreducible P) (hn : P ∉ S) (k : ℕ) :
    (supportSet (insert P S) k).card = (supportSet S k).card +
      if P.natDegree ≤ k then (supportSet (insert P S) (k-P.natDegree)).card else 0 := by
  classical
  let T := supportSet (insert P S) k
  have hgood : (T.filter fun A => ¬P ∣ A) = supportSet S k := by
    ext A
    simp only [T,supportSet,mem_filter,mem_insert]
    constructor
    · rintro ⟨⟨hm,h⟩,hnd⟩
      refine ⟨hm,fun R hr hir' hrA => ?_⟩
      rcases h R hr hir' hrA with rfl|hR
      · exact (hnd hrA).elim
      · exact hR
    · rintro ⟨hm,h⟩
      exact ⟨⟨hm,fun R hr hir' hrA => Or.inr (h R hr hir' hrA)⟩,fun hd => hn (h P hp hir hd)⟩
  have hsplit := T.card_filter_add_card_filter_not (P ∣ ·)
  rw [hgood] at hsplit
  by_cases hk : P.natDegree ≤ k
  · rw [if_pos hk]
    have he : (T.filter (P ∣ ·)).card = (supportSet (insert P S) (k-P.natDegree)).card := by
      refine card_bij' (fun A _ => A/P) (fun B _ => P*B) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hA,hd⟩ := mem_filter.mp hA
        obtain ⟨hm,h⟩ := mem_filter.mp hA
        obtain ⟨hm,hdeg⟩ := Mi.miff.mp hm
        have he := EuclideanDomain.mul_div_cancel' hp.ne_zero hd
        have hm' := hp.of_mul_monic_left (he ▸ hm)
        have hd' : P.natDegree + (A/P).natDegree = k := by
          rw [← natDegree_mul hp.ne_zero hm'.ne_zero,he,hdeg]
        exact mem_filter.mpr ⟨Mi.miff.mpr ⟨hm',by omega⟩, fun R hR hR' hRA =>
          h R hR hR' (dvd_trans hRA (EuclideanDomain.div_dvd_of_dvd hd))⟩
      · intro B hB
        obtain ⟨hm,h⟩ := mem_filter.mp hB
        obtain ⟨hm,hdeg⟩ := Mi.miff.mp hm
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨Mi.miff.mpr ⟨hp.mul hm,?_⟩,?_⟩,dvd_mul_right _ _⟩
        · rw [natDegree_mul hp.ne_zero hm.ne_zero,hdeg];omega
        · intro R hR hR' hRB
          rcases hR'.prime.dvd_or_dvd hRB with hpR|hbR
          · apply mem_insert.mpr;left
            exact eq_of_monic_of_associated hR hp (hR'.associated_of_dvd hir hpR)
          · exact h R hR hR' hbR
      · intro A hA; exact EuclideanDomain.mul_div_cancel' hp.ne_zero (mem_filter.mp hA).2
      · intro B _; exact mul_div_cancel_left₀ B hp.ne_zero
    change T.card = _
    omega
  · rw [if_neg hk,add_zero]
    have he : (T.filter (P ∣ ·)).card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hA,hd⟩ := mem_filter.mp ha
      have h := Mi.miff.mp (mem_filter.mp hA).1
      exact hk (h.2 ▸ natDegree_le_of_dvd hd h.1.ne_zero)
    change T.card = _
    omega
end
end Score5Euler
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.TrueEulerFactors
namespace BreachPort
section
-- TrueEulerFactors
open Polynomial Finset
namespace Score5Euler
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open scoped Classical

def G (S : Finset (Polynomial K)) : PowerSeries ℂ :=
   PowerSeries.mk (fun k => ((supportSet S k).card : ℂ))

theorem base_series : G (∅ : Finset (Polynomial K)) = 1 := by
  apply PowerSeries.ext
  intro k
  simp only [G,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases h : k=0
  · subst k
    have he : supportSet (∅ : Finset (Polynomial K)) 0 = {1} := by
      ext A
      simp only [supportSet,mem_filter,mem_singleton,Mi.miff,notMem_empty]
      constructor
      · intro h; exact eq_one_of_monic_natDegree_zero h.1.1 h.1.2
      · rintro rfl
        refine ⟨⟨monic_one,natDegree_one⟩,?_⟩
        intro P hP hi hd
        exact hi.not_isUnit (isUnit_of_dvd_one hd)
    simp [he]
  · have he : supportSet (∅ : Finset (Polynomial K)) k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hm,hs⟩ := mem_filter.mp ha
      obtain ⟨hm,hd⟩ := Mi.miff.mp hm
      obtain ⟨P,hP,hi,hPA⟩ := Polynomial.exists_monic_irreducible_factor A
        (Polynomial.not_isUnit_of_natDegree_pos A (by omega))
      simpa using hs P hP hi hPA
    simp [he,h]

theorem step_series (S : Finset (Polynomial K)) (P : Polynomial K) (hp : P.Monic)
    (hir : Irreducible P) (hn : P∉S) :
    G (insert P S) * (1-(PowerSeries.X : PowerSeries ℂ)^P.natDegree) = G S := by
  rw [mul_sub,mul_one]
  apply PowerSeries.ext
  intro k
  simp only [map_sub,PowerSeries.coeff_mul_X_pow',G,PowerSeries.coeff_mk]
  have he := congrArg (Nat.cast : ℕ → ℂ) (euler_step S P hp hir hn k)
  split_ifs at he ⊢ <;> push_cast at he <;> linear_combination he

theorem true_euler_inverse (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    G S * (∏ P ∈ S, (1-(PowerSeries.X : PowerSeries ℂ)^P.natDegree)) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [base_series]
  | @insert p s hps ih =>
    have hp := hS p (Finset.mem_insert_self ..)
    have hs : ∀ P ∈ s, P.Monic ∧ Irreducible P := fun P h => hS P (mem_insert_of_mem h)
    rw [prod_insert hps, ← mul_assoc, step_series s p hp.1 hp.2 hps, ih hs]

end
end Score5Euler
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.TruncatedEuler
namespace BreachPort
section
-- TruncatedEuler
open Finset
namespace Score5CutEuler
noncomputable section
def geomP (B d : ℕ) : Polynomial ℂ :=
   ∑ k ∈ range (B/d+1), ((Polynomial.X : Polynomial ℂ)^d)^k

theorem factor_exact (B d : ℕ) :
    geomP B d * (1-Polynomial.X^d) = 1-(Polynomial.X : Polynomial ℂ)^(d*(B/d+1)) := by
  unfold geomP
  rw [geom_sum_mul_neg,←pow_mul]

theorem finite_inverse_mod {ι : Type} [DecidableEq ι] (S : Finset ι) (d:ι→ℕ)
    (B:ℕ) (hd:∀ p∈S, 0<d p) :
    (Polynomial.X : Polynomial ℂ)^(B+1) ∣
      (∏ p ∈ S, geomP B (d p))*(∏ p ∈ S, (1-Polynomial.X^(d p)))-1 := by
  rw [←prod_mul_distrib]
  simp_rw [factor_exact]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hh := hd p (mem_insert_self ..)
    have hmod := Nat.mod_lt B hh
    have hval := Nat.mod_add_div B (d p)
    have hdeg : B+1 ≤ d p*(B/d p+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have hdiv := pow_dvd_pow (Polynomial.X : Polynomial ℂ) hdeg
    have hi := ih (fun x hx => hd x (mem_insert_of_mem hx))
    rw [prod_insert hp]
    set Q := ∏ i ∈ S, (1-(Polynomial.X : Polynomial ℂ)^(d i*(B/d i+1)))
    change _ ∣ (1-(Polynomial.X : Polynomial ℂ)^(d p*(B/d p+1)))*Q-1
    rw [show (1-(Polynomial.X : Polynomial ℂ)^(d p*(B/d p+1)))*Q-1 =
       (Q-1)-(Polynomial.X : Polynomial ℂ)^(d p*(B/d p+1))*Q by ring]
    exact dvd_sub hi (dvd_mul_of_dvd_left hdiv _)

theorem true_low_coeff (B : ℕ) (G H P : PowerSeries ℂ)
    (hGH : G*H=1) (hPH : PowerSeries.X^(B+1) ∣ P*H-1) (k : ℕ) (hk : k≤B) :
    PowerSeries.coeff k P = PowerSeries.coeff k G := by
  have he : (P*H-1)*G = P-G := by
    calc
      _ = P*(G*H)-G := by ring
      _ = _ := by rw [hGH,mul_one]
  have hd := dvd_mul_of_dvd_left hPH G
  rw [he] at hd
  have hzero := PowerSeries.X_pow_dvd_iff.mp hd k (by omega)
  simpa [sub_eq_zero] using hzero
end
end Score5CutEuler
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.TrueWeightedExtraction
namespace BreachPort
section
-- TrueWeightedExtraction
open Finset Polynomial UniqueFactorizationMonoid
namespace Score5Weighted
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def supp (D:K[X]) := (normalizedFactors D).toFinset
def cutP (D:K[X]) (B:ℕ) : Polynomial ℂ := ∏ p ∈ supp D, Score5CutEuler.geomP B p.natDegree
def signedP (D:K[X]) : Polynomial ℂ := ∏ p ∈ supp D, (1-Polynomial.X^p.natDegree)
theorem phases (D:K[X]) (hD:D≠0) : Score5Euler.G (supp D) * ((signedP D : Polynomial ℂ) : PowerSeries ℂ)=1 := by
  have hs : ∀ p ∈ supp D, p.Monic ∧ Irreducible p := by
    intro p hp
    have h := (Polynomial.mem_normalizedFactors_iff hD).mp (Multiset.mem_toFinset.mp hp)
    exact ⟨h.2.1,h.1⟩
  convert Score5Euler.true_euler_inverse (supp D) hs using 2
  change Polynomial.coeToPowerSeries.ringHom (∏ p ∈ supp D, (1-Polynomial.X^p.natDegree)) = _
  simp only [map_prod,map_sub,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

set_option maxHeartbeats 580000 in
theorem count_low (D:K[X]) (hD:D≠0) (B i:ℕ) (hi:i≤B) :
    (cutP D B).coeff i = (Score5DSW.smooth D i : ℂ) := by
  have ht := Score5CutEuler.finite_inverse_mod (supp D) Polynomial.natDegree B (by
    intro p hp
    have h := (Polynomial.mem_normalizedFactors_iff hD).mp (Multiset.mem_toFinset.mp hp)
    exact Irreducible.natDegree_pos h.1)
  let f : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hd := map_dvd f ht
  change f (_ ^ _) ∣ f (_*_-1) at hd
  rw [map_sub,map_one,map_mul,map_pow] at hd
  have hd' : (PowerSeries.X : PowerSeries ℂ)^(B+1) ∣
      ((cutP D B : Polynomial ℂ):PowerSeries ℂ) * ((signedP D : Polynomial ℂ):PowerSeries ℂ) - 1 := by
    simpa only [f,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,cutP,signedP] using hd
  have hl := Score5CutEuler.true_low_coeff B _ _ _ (phases D hD) hd' i hi
  simpa [f,cutP,signedP,Score5Euler.G,Score5DSW.smooth,Score5Euler.trueSupport D hD,supp]
    using hl

theorem scale_inverse (D:K[X]) (hD:D≠0) (h:ℕ) :
    Score5DSW.undo D h = (signedP D).coeff h / (Fintype.card K : ℂ)^h := by
  let q : ℂ := Fintype.card K
  have hr : PowerSeries.mk (Score5DSW.renorm D) = PowerSeries.rescale q⁻¹ (Score5Euler.G (supp D)) := by
    apply PowerSeries.ext; intro k
    simp [q,Score5Euler.G,PowerSeries.coeff_rescale,Score5DSW.renorm,Score5DSW.smooth,
      Score5Euler.trueSupport D hD,supp,div_eq_mul_inv,mul_comm]
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (Score5DSW.renorm D)) ≠ 0 := by
    simp [PowerSeries.constantCoeff_mk,Score5DSW.renorm,Score5DSW.smooth_zero]
  have hm := congrArg (PowerSeries.rescale q⁻¹) (phases D hD)
  rw [map_mul,map_one,←hr,mul_comm] at hm
  have hv := (PowerSeries.inv_eq_iff_mul_eq_one h0).mpr hm
  rw [Score5DSW.undo,hv, PowerSeries.coeff_rescale,Polynomial.coeff_coe,inv_pow,div_eq_mul_inv,mul_comm]

theorem true_weighted_extraction (D:K[X]) (hD:D≠0) (B i h N:ℕ) (z:ℂ)
    (hz:IsPrimitiveRoot z N) (hi:i≤B) (hP:(cutP D B).natDegree<N)
    (hQ:(signedP D).natDegree<N) (hiN:i<N) (hhN:h<N) :
    (∑ s ∈ range N, ∑ t ∈ range N,
      ((cutP D B).eval (z^s)*((z^i)⁻¹)^s)*((signedP D).eval (z^t)*((z^h)⁻¹)^t)) /
      ((N:ℂ)^2 * (Fintype.card K : ℂ)^(i+h)) = Score5DSW.renorm D i * Score5DSW.undo D h := by
  rw [← div_div,Score5Filter.bi_extract _ _ _ hz hP hQ hiN hhN,count_low D hD B i hi,
    scale_inverse D hD h,Score5DSW.renorm,pow_add,mul_div_mul_comm]
end
end Score5Weighted
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakSelected
namespace BreachPort
section
-- WeakSelected
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem sample_selected (p : Rows K→Prop) (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
  (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (f : Polynomial K→ℂ) (b : K→ℂ)
  (a H : ℕ) (ds : Multiset ℕ) (r j : ℕ) :
  let s := Seat6Partition.rows K a H
  let B := (Fintype.piFinset (fun _ : Fin 4 => s)).filter p
  let W := wt4 (rowweight f b H ds)
  let θ : Polynomial K := X^(a-H)
  DSWSharedReal.sample p ψ f b a H ds r j =
    (∑ x ∈ B, if window (prodD x) (θ*num4 x) j then
      W x * cfreq ψ r (prodD x) (num4 x) else 0).re /
        (Fintype.card K:ℝ)^(4*(a+H)+r) := by
  classical
  let s := Seat6Partition.rows K a H
  let B := (Fintype.piFinset (fun _ : Fin 4 => s)).filter p
  let W := wt4 (rowweight f b H ds)
  let θ : Polynomial K := X^(a-H)
  let V := Mi.V K j
  let M := Mi.M K r
  let U := fun c : Polynomial K => (Mi.V K r).filter (fun w => IsCoprime w c)
  let G := fun (x : Rows K) (u c w : Polynomial K) => if IsCoprime c (prodD x) then
    W x*Mi.E ψ (prodD x) (θ*u*num4 x)*Mi.E ψ c (w*invNum c x) else 0
  let F := fun x : Rows K => if window (prodD x) (θ*num4 x) j then W x*cfreq ψ r (prodD x) (num4 x) else 0
  have hmon (x : Rows K) (hx : x ∈ B) (i : Fin 4) : (x i).1.Monic :=
    (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).1).1
  have at0 (u c w : Polynomial K) (hc : c∈M) (v : Polynomial K×Polynomial K) :
      DSWSharedReal.atom ψ f b a H r ds u c w v =
      rowweight f b H ds v * rowphase ψ θ u c w v := by
    obtain ⟨hm,hd⟩ := Mi.miff.mp hc
    simp only [DSWSharedReal.atom,Seat6PrimitiveRow.term,rowweight,rowphase,θ,
      inverse_selection v.1 c r hm hd]
    by_cases h : IsCoprime v.2 v.1 <;> by_cases h' : Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1 = ds <;>
        by_cases h'' : IsCoprime v.1 c <;> simp [h,h',h'',mul_assoc]
  have H0 : (∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, ∑ x ∈ B,
    DSWSharedReal.quadTerm (DSWSharedReal.atom ψ f b a H r ds u c w) x) =
       (Fintype.card K:ℂ)^j * (∑ x ∈ B,F x) := by
    calc
      _ = ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, ∑ x ∈ B, G x u c w := by
        apply sum_congr rfl; intro u hu
        apply sum_congr rfl; intro c hc
        apply sum_congr rfl; intro w hw
        apply sum_congr rfl; intro x hx
        simp only [DSWSharedReal.quadTerm,at0 u c w hc]
        exact four_phase ψ ha hn (rowweight f b H ds) x (hmon x hx) θ u c w
      _ = ∑ x ∈ B, ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, G x u c w := by
        simp_rw [sum_comm (s:=U _) (t:=B)]
        simp_rw [sum_comm (s:=M) (t:=B)]
        rw [sum_comm]
      _ = _ := by
        rw [mul_sum]; apply sum_congr rfl; intro x hx
        exact fixed_tuple ψ ha hn hne _ x (hmon x hx) θ r j
  have Hr := congrArg Complex.re H0
  simp only [Complex.re_sum,Complex.mul_re,←Nat.cast_pow,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at Hr
  change (∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, (∑ x ∈ B, DSWSharedReal.quadTerm
    (DSWSharedReal.atom ψ f b a H r ds u c w) x).re) / _ = _
  have he : (∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, (∑ x ∈ B, DSWSharedReal.quadTerm
    (DSWSharedReal.atom ψ f b a H r ds u c w) x).re) =
      (Fintype.card K:ℝ)^j*(∑ x ∈ B,F x).re := by
    simpa [←Nat.cast_pow,Complex.re_sum] using Hr
  rw [he,pow_add (Fintype.card K:ℝ) (4*(a+H)+r) j]
  have hq : (Fintype.card K:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp <;> rfl
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MixedKernel3
namespace BreachPort
section
-- MixedKernel3
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def marks (g:K[X]→ℂ) (x:Rows K) := ∏ i, ∏ p∈Score5Weighted.supp (x i).1, g p

private theorem mul_rowweight (f g:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ)
   (v:K[X]×K[X]) (hm:v.1.Monic) :
   rowweight (fun p=>f p*g p) b H ds v =
     rowweight f b H ds v*(∏p∈Score5Weighted.supp v.1,g p) := by
  classical
  by_cases h : IsCoprime v.2 v.1 ∧ Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1=ds
  · simp only [rowweight,if_pos h,Seat6PrimitiveRow.W]
    have hn := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp h.2.1
    rw [Score5Weighted.supp,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,hn.dedup]
    have he (l : Multiset K[X]) :
        (l.map (fun p=>f p*g p)).prod=(l.map f).prod*(l.map g).prod := by
      induction l using Multiset.induction_on with
      | empty => simp
      | cons p l ih => simp only [Multiset.map_cons,Multiset.prod_cons,ih]; ring
    rw [he];ring
  · simp [rowweight,h]

private theorem mixed_at (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w:K[X]) (hc:c∈Mi.M K r) :
    let R := fun F=>Seat6ExactRow.prim ψ F b a H r ds u c w
    let G := fun p=>f p*g p
    let J := fun p=>f p*star (g p)
    R G*R G*star (R J*R J)=
      ∑ x ∈ Fintype.piFinset (fun _ :Fin 4 => Seat6Partition.rows K a H),
      marks g x * ∏ i, pick4 i (rowweight f b H ds (x i)*rowphase ψ (X^(a-H)) u c w (x i)) := by
  classical
  intro R G J
  let s := Seat6Partition.rows K a H
  let z := fun v=>rowweight f b H ds v*rowphase ψ (X^(a-H)) u c w v
  let m := fun v :K[X]×K[X]=>∏ p∈Score5Weighted.supp v.1,g p
  have vmon (v:K[X]×K[X]) (hv:v∈s) := (Mi.miff.mp (mem_product.mp hv).1).1
  have G0 : R G = ∑ v ∈ s,m v*z v := by
    rw [show R G=_ from primitive_row ψ G b a H r ds u c w hc]
    apply sum_congr rfl;intro v hv
    rw [show rowweight G b H ds v=_ from mul_rowweight f g b H ds v (vmon v hv)]
    dsimp [m,z];ring
  have J0 : R J = ∑ v ∈ s,(conj (m v))*z v := by
    rw [show R J=_ from primitive_row ψ J b a H r ds u c w hc]
    apply sum_congr rfl;intro v hv
    rw [show rowweight J b H ds v=_ from mul_rowweight f (fun p=>star (g p)) b H ds v (vmon v hv)]
    simp only [z,m,map_prod,Complex.star_def];ring
  have h (i:Fin 4) : (∑ v∈s,m v * pick4 i (z v))=if i.val<2 then R G else conj (R J) := by
    by_cases hi:i.val<2 <;> simp [pick4,hi,G0,J0,map_sum]
  change _=∑ x∈Fintype.piFinset (fun _ : Fin 4 => s), (∏ i,m (x i)) * ∏ i,pick4 i (z (x i))
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun _ : Fin 4=>s) (fun i v=>m v * pick4 i (z v))]
  simp_rw [h]
  rw [Fin.prod_univ_four]
  simp only [show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
    show ¬((2:Fin 4):ℕ)<2 by decide,show ¬((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false,
    Complex.star_def,map_mul]
  ring

def markedKernel (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :=
  ∑ x ∈ Fintype.piFinset (fun _ :Fin 4=>Seat6Partition.rows K a H),
     if window (prodD x) (X^(a-H)*num4 x) j then
       wt4 (rowweight f b H ds) x * marks g x * cfreq ψ r (prodD x) (num4 x) else 0

theorem mixed_kernel_eq (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
   let R:=Seat6Mixed.valR ψ b a H r ds
   let G:=fun p=>f p*g p
   let J:=fun p=>f p*star (g p)
   (∑ o ∈ Seat6Conclude.sample K r j,R G o*R G o*star (R J o*R J o)) =
     (Fintype.card K:ℂ)^j*markedKernel ψ f g b a H ds r j := by
  classical
  intro R G J
  let B:=Fintype.piFinset (fun _ : Fin 4=>Seat6Partition.rows K a H)
  let W:=wt4 (rowweight f b H ds)
  let θ:K[X]:=X^(a-H)
  let V:=Mi.V K j
  let M:=Mi.M K r
  let U:=fun c:K[X]=>(Mi.V K r).filter (fun w=>IsCoprime w c)
  let F:=fun (x:Rows K) (u c w:K[X])=>if IsCoprime c (prodD x) then
      (W x*marks g x)*Mi.E ψ (prodD x) (θ*u*num4 x)*Mi.E ψ c (w*invNum c x) else 0
  have hm (x:Rows K) (hx:x∈B) (i:Fin 4) : (x i).1.Monic :=
    (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1).1
  have h0 : (∑ o ∈ Seat6Conclude.sample K r j, R G o*R G o*star (R J o*R J o)) =
    ∑ u∈V,∑ c∈M,∑ w∈U c,∑ x∈B,F x u c w := by
    have expand : (∑ o ∈ Seat6Conclude.sample K r j,R G o*R G o*star (R J o*R J o)) =
      ∑ u∈V,∑ c∈M,∑ w∈U c, R G (u,c,w)*R G (u,c,w)*star (R J (u,c,w)*R J (u,c,w)) := by
      simp only [Seat6Conclude.sample,sum_product,sum_filter,V,M,U]
    rw [expand]
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro c hc
    apply sum_congr rfl;intro w _
    rw [show R G (u,c,w)*R G (u,c,w)*star (R J (u,c,w)*R J (u,c,w))=_ from mixed_at ψ f g b a H r ds u c w hc]
    apply sum_congr rfl;intro x hx
    rw [four_phase ψ ha hn _ x (hm x hx) _ u c w]
    dsimp [F,W,θ]
    split <;> ring
  rw [h0]
  simp_rw [sum_comm (s:=U _) (t:=B)]
  simp_rw [sum_comm (s:=M) (t:=B)]
  rw [sum_comm (s:=V) (t:=B),markedKernel,mul_sum]
  apply sum_congr rfl;intro x hx
  exact fixed_tuple ψ ha hn hne _ x (hm x hx) θ r j

theorem mixed_kernel_bound {C:ℝ} (hC:0<C) (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
   (hn:∀x,‖ψ x‖=1) (hne:∃x,ψ x≠1) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ)
   (hf:∀p,‖f p‖≤1) (hg:∀p:K[X],p.natDegree∈ds → ‖g p‖≤C) (M:ℝ)
   (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1)→DSWMain.K4 ψ F b a H ds r j≤M) :
    ‖markedKernel ψ f g b a H ds r j‖ / (Fintype.card K:ℝ)^(4*(a+H)+r) ≤ C^(4*ds.card)*M := by
  have h:=Seat6Mixed.actual_signed_markedK4 hC ψ b a H r j ds f g hf hg M hK
  dsimp only at h
  rw [mixed_kernel_eq ψ ha hn hne f g b a H ds r j,norm_mul,norm_pow,Complex.norm_natCast,
    pow_add (Fintype.card K:ℝ) (4*(a+H)+r) j] at h
  have hq:(Fintype.card K:ℝ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rwa [mul_comm ((Fintype.card K:ℝ)^j),mul_div_mul_right _ _ (pow_ne_zero _ hq)] at h
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WindowRef
namespace BreachPort
section
-- WindowRef

open Finset

theorem Score5Ref.DswCoprimeDivisorWindowInversion : (by
  classical
  exact ∀ (L B : ℕ) (d u v : ℕ → ℂ), 1 ≤ L → L ≤ B →
    (∀ k ≤ B + L - 1, d k = d (B + L - 1 - k)) →
    let conv := fun (f g : ℕ → ℂ) (r : ℕ) => ∑ i ∈ Finset.range (r+1), f i * g (r-i)
    let C := conv u (fun k => d k - (if k = 0 then 0 else d (k-1)))
    (∀ r : ℕ, conv v u r = if r = 0 then 1 else 0) →
    (∑ r ∈ Finset.Icc L B, C r) =
      ∑ i ∈ Finset.Icc 1 B, u i * ∑ l ∈ Finset.Ico (L-i) (L+i), conv v C l) := by
  intro L B d u v hL hB hs conv C h
  let e (k : ℕ) := d k - (if k = 0 then 0 else d (k-1))
  have hm (f g : ℕ → ℂ) : PowerSeries.mk (conv f g) = .mk f * .mk g := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm
  have hv : PowerSeries.mk (conv v u) = 1 := by
    ext n
    rw [PowerSeries.coeff_mk, h, PowerSeries.coeff_one]
  have he : conv v C = e := by
    have he' : PowerSeries.mk (conv v (conv u e)) = PowerSeries.mk e := by
      rw [hm, hm, ← mul_assoc, ← hm, hv, one_mul]
    ext n
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) he'
  let F (j : ℕ) := ∑ l ∈ range j, e l
  have hf (j : ℕ) : F (j+1) = d j := by
    unfold F
    rw [sum_range_succ']
    simp only [e, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [sum_range_sub]
    simp
  have hp (k : ℕ) (hk : k ≤ B + 1) :
      ∑ r ∈ range k, C r = ∑ i ∈ range (B+1), u i * F (k-i) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [sum_range_succ, ih (by omega)]
      change _ + (∑ i ∈ range (k+1), u i * e (k-i)) = _
      have hi : (∑ i ∈ range (k+1), u i * e (k-i)) =
          ∑ i ∈ range (B+1), if i ≤ k then u i * e (k-i) else 0 := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [mem_range, mem_filter]
        omega
      rw [hi, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hki : i ≤ k
      · rw [ite_eq_left hki, show k+1-i = k-i+1 by omega, ← mul_add]
        simp [F, sum_range_succ]
      · rw [ite_eq_right hki, show k+1-i = k-i by omega, add_zero]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub C (by omega),
    hp _ le_rfl, hp L (by omega), ← sum_sub_distrib, he]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  simp only [sum_range_one, Nat.sub_zero, add_zero, Ico_self, sum_empty, mul_zero, sub_zero]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [sum_Ico_eq_sub _ (by omega), mul_sub]
  change u i * F (B + 1 - i) - _ = u i * F (L + i) - _
  rw [show B+1-i = B-i+1 by omega, show L+i = (L+i-1)+1 by omega, hf, hf,
    hs (B-i) (by omega), show B+L-1-(B-i) = L+i-1 by omega]
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.NarrowWindow
namespace BreachPort
section
-- NarrowWindow
open Polynomial Finset
namespace Score5DSW
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem actualWindow (ψ : K → ℂ)
    (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1)
    (D x : Polynomial K) (hD : D ≠ 0) (hx : x ≠ 0) (hDx : IsCoprime D x)
    (L B : ℕ) (hL : 1≤L) (hLB : L≤B) (hdeg : x.natDegree=B+L-1) :
    ∑ r ∈ Finset.Icc L B, summed ψ D x r =
      ∑ i ∈ Finset.Icc 1 B, renorm D i * ∑ l ∈ Finset.Ico (L-i) (L+i),
        ∑ h ∈ Finset.range (l+1), undo D h * summed ψ D x (l-h) := by
  classical
  have hw := Score5Ref.DswCoprimeDivisorWindowInversion L B
    (fun i => ((divis x i).card : ℂ)) (renorm D) (undo D) hL hLB
    (fun k h => by
      have H := degreeComplement x hx k (by omega)
      rw [hdeg] at H
      exact congrArg (Nat.cast : ℕ → ℂ) H)
    (undo_convolution D)
  have hsum (r : ℕ) := normalizedRamanujan ψ ha hn hne D x hD hx hDx r
  dsimp only at hw
  simpa only [hsum,renorm] using hw

end
end Score5DSW
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.NumeratorRef
namespace BreachPort
section
-- NumeratorRef



theorem Score5Ref.DswCoprimeRowNumerator : (by
  classical
  exact ∀ (K : Type) [Field K] (n : ℕ) (A t : Fin n → Polynomial K), 1 ≤ n →
    (∀ i, (A i).Monic ∧ 0 < (A i).natDegree ∧ IsCoprime (t i) (A i)) →
    (∀ i k, i ≠ k → IsCoprime (A i) (A k)) →
    let X := ∑ i : Fin n, t i * ∏ k ∈ Finset.univ.erase i, A k
    X ≠ 0 ∧ IsCoprime X (∏ i : Fin n, A i)) := by
  classical
  intro K _ n A t hn hA hpair X
  let f (i : Fin n) := t i * ∏ k ∈ Finset.univ.erase i, A k
  have h (i : Fin n) : IsCoprime X (A i) := by
    have ho : A i ∣ ∑ j ∈ Finset.univ.erase i, f j := by
      apply Finset.dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem A (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩)
    obtain ⟨q, hq⟩ := ho
    have ht : IsCoprime (f i) (A i) :=
      (hA i).2.2.mul_left (IsCoprime.prod_left fun j hj =>
        hpair j i (Finset.mem_erase.mp hj).1)
    change IsCoprime (∑ j, f j) (A i)
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), hq]
    exact ht.add_mul_left_left q
  refine ⟨fun hx => ?_, IsCoprime.prod_right fun i _ => h i⟩
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨a,b,hab⟩ := h i
  rw [hx, mul_zero, zero_add] at hab
  have hu : IsUnit (A i) := ⟨⟨A i, b, (mul_comm _ _).trans hab, hab⟩, rfl⟩
  exact (hA i).2.1.ne' (Polynomial.natDegree_eq_zero_of_isUnit hu)
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.NarrowShell
namespace BreachPort
section
-- NarrowShell
open Polynomial Finset DSWWeak
namespace Score5Shell
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def pairwise (x : Rows K) := ∀ i l : Fin 4, i≠l → IsCoprime (x i).1 (x l).1
def infinityIndicator (x : Rows K) (a H j:ℕ) : ℂ := if window (prodD x) (X^(a-H)*num4 x) j then 1 else 0

theorem numerator_package (x:Rows K) (a H:ℕ) (hH:1≤H) (hHa:H≤a)
    (hA:∀ i, (x i).1∈Mi.M K a) (ht:∀ i,(x i).2∈Mi.V K H)
    (hprim:∀ i,IsCoprime (x i).2 (x i).1) (hp:pairwise x) :
    prodD x ≠ 0 ∧ (prodD x).natDegree=4*a ∧ num4 x≠0 ∧
      IsCoprime (prodD x) (num4 x) ∧ (num4 x).natDegree<3*a+H := by
  have hm (i) := Mi.miff.mp (hA i)
  have hz := Score5Ref.DswCoprimeRowNumerator K 4
    (fun i=>(x i).1) (fun i=>signed i (x i).2) (by decide)
    (fun i=>⟨(hm i).1,by rw [(hm i).2];omega, by
      unfold signed
      split_ifs <;> first | exact hprim i | exact (hprim i).neg_left⟩) hp
  refine ⟨(monic_prod_of_monic _ _ (fun i _ => (hm i).1)).ne_zero,?_,hz.1,hz.2.symm,?_⟩
  · unfold prodD
    rw [natDegree_prod_of_monic _ _ (fun i _ => (hm i).1)]
    simp [fun i => (hm i).2]
  · unfold num4
    have hbound : ∀i:Fin 4, (signed i (x i).2).natDegree ≤ H-1 := by
      intro i
      have H0 := Mi.memV.mp (ht i)
      have hT : (x i).2.natDegree < H := by
        by_cases hz : (x i).2=0
        · simp [hz]; omega
        · exact (natDegree_lt_iff_degree_lt hz).mpr H0
      unfold signed;split
      · omega
      · rw [Polynomial.natDegree_neg];omega
    suffices H' : (∑ i, signed i (x i).2 * ∏ k ∈ univ.erase i, (x k).1).natDegree ≤ (H-1)+3*a by omega
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans (Nat.add_le_add (hbound i) ?_)
    rw [natDegree_prod_of_monic _ _ (fun k _ => (hm k).1)]
    simp [fun i => (hm i).2,Finset.card_erase_of_mem]

theorem window_shadow (x:Rows K) (a H j:ℕ) (hH:1≤H) (hHa:H≤a)
    (hd0:prodD x ≠ 0) (hd:(prodD x).natDegree=4*a) (hz:num4 x≠0)
    (hb:(num4 x).natDegree<3*a+H) :
    infinityIndicator x a H j - infinityIndicator x a H (j+1) =
      if (num4 x).natDegree+j+1=3*a+H then 1 else 0 := by
  have hx : X^(a-H)*num4 x≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hz
  have hxdeg : (X^(a-H)*num4 x).natDegree = a-H+(num4 x).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow]
  have hrem : (X^(a-H)*num4 x) % (prodD x)=X^(a-H)*num4 x := by
    apply (Polynomial.mod_eq_self_iff hd0).mpr
    rw [degree_eq_natDegree hx,degree_eq_natDegree hd0]
    exact_mod_cast (show (X^(a-H)*num4 x).natDegree<(prodD x).natDegree by omega)
  simp only [infinityIndicator,window,hrem,hx,false_or,hxdeg,hd]
  split_ifs <;> first | omega | norm_num <;> omega

theorem actual_pairwise_window (ψ:K→ℂ)
    (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1) (ht0:∃s,ψ s≠1)
    (x:Rows K) (a H j L B:ℕ) (hH:1≤H) (hHa:H≤a)
    (hA:∀i,(x i).1∈Mi.M K a) (ht:∀i,(x i).2∈Mi.V K H)
    (hprim:∀i,IsCoprime (x i).2 (x i).1) (hp:pairwise x)
    (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) :
    (infinityIndicator x a H j - infinityIndicator x a H (j+1)) *
      (∑ r∈Icc L B, Score5DSW.summed ψ (prodD x) (num4 x) r) =
    (infinityIndicator x a H j - infinityIndicator x a H (j+1)) *
      ∑ i∈Icc 1 B,Score5DSW.renorm (prodD x) i *
        ∑ l∈Ico (L-i) (L+i),∑ h∈range (l+1),Score5DSW.undo (prodD x) h *
          Score5DSW.summed ψ (prodD x) (num4 x) (l-h) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := numerator_package x a H hH hHa hA ht hprim hp
  rw [window_shadow x a H j hH hHa h1 h2 h3 h5]
  split_ifs with he
  · simp only [one_mul]
    exact Score5DSW.actualWindow ψ ha hn ht0 _ _ h1 h3 h4 L B hL hLB (by omega)
  · simp
end
end Score5Shell
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ExactCoprimeSelector
namespace BreachPort
section
-- ExactCoprimeSelector
open Finset Polynomial UniqueFactorizationMonoid
namespace Score5Markers
noncomputable section
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def distinctRows (S : Fin 4→Finset ι) := ∀ i j:Fin 4, i≠j → Disjoint (S i) (S j)
theorem multiplicity_bound_iff (S:Fin 4→Finset ι) :
     (∀ p,multiplicity S p≤1) ↔ distinctRows S := by
  have hm (p:ι) : multiplicity S p = (univ.filter (fun i=>p∈S i)).card := by
    rw [card_filter];rfl
  constructor
  · intro h i j hj
    rw [Finset.disjoint_left]
    intro p hip hjp
    have hh := h p
    rw [hm,card_le_one] at hh
    exact hj (hh i (mem_filter.mpr ⟨mem_univ _,hip⟩) j (mem_filter.mpr ⟨mem_univ _,hjp⟩))
  · intro h p
    rw [hm,card_le_one]
    intro i hi j hj
    by_contra ne
    exact (Finset.disjoint_left.mp (h i j ne)) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem exact_selector (S:Fin 4→Finset ι) (w:ι→ℂ) :
    (∏ p, if multiplicity S p=0 then 1 else if multiplicity S p=1 then w p else 0) =
      if distinctRows S then ∏ i:Fin 4,∏p∈S i,w p else 0 := by
  classical
  split_ifs with h
  · rw [defactor S]
    apply prod_congr rfl
    intro p _
    have hp := (multiplicity_bound_iff S).mpr h p
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hz | ho
    · simp [hz]
    · simp [ho]
  · have hn := mt (multiplicity_bound_iff S).1 h
    obtain ⟨p,hp⟩ := not_forall.mp hn
    apply prod_eq_zero (mem_univ p)
    simp [show multiplicity S p≠0 by omega,show multiplicity S p≠1 by omega]
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem poly_disjoint_iff (A B:K[X]) (ha:A≠0) (hb:B≠0) :
    Disjoint (normalizedFactors A).toFinset (normalizedFactors B).toFinset ↔ IsCoprime A B := by
  constructor
  · intro h
    apply IsRelPrime.isCoprime
    intro x hxA hxB
    by_contra hu
    have hx : x ≠ 0 := by intro e;simpa [e,ha] using hxA
    obtain ⟨p,hp,hpi,hpx⟩ := Polynomial.exists_monic_irreducible_factor x hu
    have hpA := (Polynomial.mem_normalizedFactors_iff ha).mpr ⟨hpi,hp,dvd_trans hpx hxA⟩
    have hpB := (Polynomial.mem_normalizedFactors_iff hb).mpr ⟨hpi,hp,dvd_trans hpx hxB⟩
    exact Finset.disjoint_left.mp h (Multiset.mem_toFinset.mpr hpA) (Multiset.mem_toFinset.mpr hpB)
  · intro h
    exact Multiset.disjoint_toFinset.mpr (disjoint_normalizedFactors h.isRelPrime)
end
end Score5Markers
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.TrueRowEuler
namespace BreachPort
section
-- TrueRowEuler
open Finset Polynomial UniqueFactorizationMonoid Score5Weighted
namespace Score5Weights
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def g (B:ℕ) (z z':ℂ) (p:K[X]) := (Score5CutEuler.geomP B p.natDegree).eval z * (1-z'^p.natDegree)

theorem g_bound (B:ℕ) (z z':ℂ) (p:K[X]) (hz:‖z‖=1) (hz':‖z'‖=1) :
    ‖g B z z' p‖ ≤ 2*(B/p.natDegree+1:ℕ) := by
  have hf := Score5Filter.truncated_prime_bound z z' hz hz' p.natDegree (B/p.natDegree)
  simpa only [g,Score5CutEuler.geomP,Polynomial.eval_finsetSum,Polynomial.eval_pow,
    Polynomial.eval_X,←pow_mul,Nat.mul_comm p.natDegree,mul_comm] using hf

theorem prod_support (A:Fin 4→K[X]) (h:∀i,A i≠0) :
    supp (∏i,A i)=univ.biUnion (fun i=>supp (A i)) := by
  ext p
  simp only [supp,Fin.prod_univ_four,Multiset.mem_toFinset,mem_biUnion,mem_univ,true_and]
  rw [normalizedFactors_mul (mul_ne_zero (mul_ne_zero (h 0) (h 1)) (h 2)) (h 3),
      normalizedFactors_mul (mul_ne_zero (h 0) (h 1)) (h 2),normalizedFactors_mul (h 0) (h 1)]
  simp only [Multiset.mem_add]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto



theorem factor_actual (A:Fin 4→K[X]) (h:∀i,A i≠0)
    (hc:∀i j:Fin 4,i≠j→IsCoprime (A i) (A j)) (B:ℕ) (z z':ℂ) :
    (cutP (∏i,A i) B).eval z * (signedP (∏i,A i)).eval z' =
       ∏ i, ∏ p∈supp (A i),g B z z' p := by
  have hh:Set.PairwiseDisjoint (↑(univ:Finset (Fin 4))) (fun i=>supp (A i)) :=
    fun i _ j _ hi => (Score5Markers.poly_disjoint_iff _ _ (h i) (h j)).mpr (hc i j hi)
  unfold cutP signedP g
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
  rw [←Finset.prod_mul_distrib,prod_support A h, Finset.prod_biUnion hh]
end
end Score5Weights
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.RealCoprimeInv
namespace BreachPort
section
-- RealCoprimeInv
open Finset Polynomial DSWWeak Score5Shell
namespace Score5Actual
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 900000 in
abbrev rows (K:Type) [Field K] [Fintype K] [DecidableEq K] (a H:ℕ) :=
  (Fintype.piFinset (fun _:Fin 4=>Seat6Partition.rows K a H)).filter DSWSharedReal.pairwise
set_option maxHeartbeats 900000 in
def wt (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K) := wt4 (rowweight f b H ds) x

set_option maxHeartbeats 900000 in
theorem no_prim (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K)
    (h:¬∀i,IsCoprime (x i).2 (x i).1) : wt f b H ds x=0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  unfold wt wt4
  apply prod_eq_zero (mem_univ i)
  have h0 : rowweight f b H ds (x i)=0 := by unfold rowweight; exact if_neg (fun hi0 => hi hi0.1)
  simp [pick4,h0]

set_option maxHeartbeats 900000 in
theorem normalized_sample (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t)
    (hn:∀s,‖ψ s‖=1) (hψ:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ)
    (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
    DSWSharedReal.sample DSWSharedReal.pairwise ψ f b a H ds r j =
      (∑x∈rows K a H,wt f b H ds x * infinityIndicator x a H j *
            Score5DSW.summed ψ (prodD x) (num4 x) r).re / (Fintype.card K:ℝ)^(4*(a+H)) := by
  rw [sample_selected _ ψ ha hn hψ]
  have hh (x:Rows K) :
      wt f b H ds x * infinityIndicator x a H j * Score5DSW.summed ψ (prodD x) (num4 x) r =
       (if window (prodD x) (X^(a-H)*num4 x) j then wt f b H ds x*cfreq ψ r (prodD x) (num4 x) else 0) /
         (((Fintype.card K:ℝ)^r:ℝ):ℂ) := by
    simp only [infinityIndicator,Score5DSW.summed,cfreq,Complex.ofReal_pow,Complex.ofReal_natCast]
    split_ifs <;> simp [mul_div_assoc]
  simp_rw [hh]
  rw [← Finset.sum_div,Complex.div_ofReal_re,div_div,pow_add]
  simp [wt,rows,mul_comm]



set_option maxHeartbeats 900000 in
theorem original_coprime_inverse (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t)
    (hn:∀s,‖ψ s‖=1) (hψ:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ)
    (a H j L B:ℕ) (ds:Multiset ℕ) (hH:1≤H) (hHa:H≤a)
    (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) :
    DSWSharedReal.shell DSWSharedReal.pairwise ψ f b a H ds (Icc L B) j =
      (∑x∈rows K a H,wt f b H ds x *
       (infinityIndicator x a H j-infinityIndicator x a H (j+1)) *
       (∑i∈Icc 1 B,Score5DSW.renorm (prodD x) i *
        ∑l∈Ico (L-i) (L+i),∑h∈range (l+1),Score5DSW.undo (prodD x) h *
        Score5DSW.summed ψ (prodD x) (num4 x) (l-h))).re /
           (Fintype.card K:ℝ)^(4*(a+H)) := by
  unfold DSWSharedReal.shell
  simp_rw [normalized_sample ψ ha hn hψ, ←sub_div, ←Complex.sub_re,←Finset.sum_sub_distrib,
    show ∀(W s a b:ℂ), W*a*s-W*b*s=(W*(a-b))*s by intros;ring]
  rw [←Finset.sum_div,←Complex.re_sum,Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  rw [←mul_sum]
  by_cases hp:∀i,IsCoprime (x i).2 (x i).1
  · rw [mul_assoc,mul_assoc]
    apply congrArg (fun v : ℂ => wt f b H ds x * v)
    apply actual_pairwise_window ψ ha hn hψ x a H j L B hH hHa _ _ hp
      (mem_filter.mp hx).2 hL hLB hBL
    · intro i;exact (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).1
    · intro i;exact (mem_erase.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).2).2
  · simp [no_prim f b H ds x hp]
end
end Score5Actual
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.UniformFrequencyGrid
namespace BreachPort
section
-- UniformFrequencyGrid
open Finset Polynomial Score5Weighted
namespace Score5Grid
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]



theorem common_grid {ι:Type} (s:Finset ι) (D:ι→K[X]) (B i h:ℕ) (hi:i≤B) :
    ∃ (N:ℕ) (z:ℂ), 0<N ∧ IsPrimitiveRoot z N ∧ ‖z‖=1 ∧
    ∀ x∈s, D x≠0 →
    (∑ v∈range N,∑ w∈range N,((cutP (D x) B).eval (z^v)*((z^i)⁻¹)^v)*
        ((signedP (D x)).eval (z^w)*((z^h)⁻¹)^w)) /
        ((N:ℂ)^2*(Fintype.card K:ℂ)^(i+h)) =
      Score5DSW.renorm (D x) i * Score5DSW.undo (D x) h := by
  classical
  let N := s.sup (fun x=>max (cutP (D x) B).natDegree (signedP (D x)).natDegree) + i + h + 1
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  have hN : 0<N := Nat.succ_pos _
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  refine ⟨N,z,hN,hz,hz.norm'_eq_one hN.ne',?_⟩
  intro x hx hd
  have hp := Finset.le_sup (f:=fun x=>max (cutP (D x) B).natDegree (signedP (D x)).natDegree) hx
  apply true_weighted_extraction _ hd B i h N z hz hi
  all_goals dsimp only [N]; omega

theorem uniform_prime_mark {κ:ℝ} {n B m:ℕ} (p:K[X]) (z z':ℂ)
    (hn:0<n) (hB:B≤4*n) (hd:κ*(n:ℝ)<p.natDegree) (hκ:0<κ) (hm:4≤κ*(m:ℝ))
    (hz:‖z‖=1) (hz':‖z'‖=1) :
    ‖Score5Weights.g B z z' p‖ ≤ (2*(m+1):ℕ) := by
  have hdp : 0<p.natDegree := by exact_mod_cast lt_trans (mul_pos hκ (by exact_mod_cast hn)) hd
  have hmn := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n : 0≤(n:ℝ))
  have hnm := mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg m : 0≤(m:ℝ))
  have H0 : 4*n≤p.natDegree*m := by
    exact_mod_cast (show 4*(n:ℝ)≤(p.natDegree:ℝ)*m by nlinarith only [hmn,hnm])
  have hq : B/p.natDegree≤ m := by
    apply Nat.le_trans (Nat.div_le_div_right (hB.trans H0))
    rw [Nat.mul_comm,Nat.mul_div_cancel _ hdp]
  apply (Score5Weights.g_bound B z z' p hz hz').trans
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.succ_le_succ hq)
end
end Score5Grid
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.GridKernel3
namespace BreachPort
section
-- GridKernel3
open Finset Polynomial DSWWeak Score5Weighted
open scoped Classical ComplexConjugate
noncomputable section
namespace GridKernel3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


theorem grid_bound (s:Finset (Rows K)) (A:Rows K→ℂ) (hmon:∀x∈s,∀i,(x i).1.Monic)
  (hcp:∀x∈s,DSWSharedReal.pairwise x) (B i h:ℕ) (hi:i≤B) (U:ℝ)
  (hU:∀z z':ℂ,‖z‖=1→‖z'‖=1→
       ‖∑ x∈s,A x*marks (Score5Weights.g B z z') x‖≤U) :
    ‖∑x∈s,A x * Score5DSW.renorm (prodD x) i * Score5DSW.undo (prodD x) h‖ ≤
      U/(Fintype.card K:ℝ)^(i+h) := by
  classical
  obtain ⟨N,z,hN,_,hz,hgrid⟩:=Score5Grid.common_grid s prodD B i h hi
  let ph:=fun v w:ℕ=>((z^i)⁻¹)^v*((z^h)⁻¹)^w
  let Z:=fun v w:ℕ=>∑x∈s,A x*marks (Score5Weights.g B (z^v) (z^w)) x
  have hg (x:Rows K) (hx:x∈s) :=
    hgrid x hx ((monic_prod_of_monic _ _ (fun k _=>hmon x hx k)).ne_zero)
  have he (x:Rows K) (hx:x∈s) (v w:ℕ) :
       ((cutP (prodD x) B).eval (z^v)*((z^i)⁻¹)^v)*
        ((signedP (prodD x)).eval (z^w)*((z^h)⁻¹)^w) =
        ph v w * marks (Score5Weights.g B (z^v) (z^w)) x := by
    have hr:=Score5Weights.factor_actual (fun k=>(x k).1) (fun k=>(hmon x hx k).ne_zero)
      (hcp x hx) B (z^v) (z^w)
    change _=ph v w*(∏ k, ∏ p∈Score5Weighted.supp (x k).1,Score5Weights.g B (z^v) (z^w) p)
    rw [←hr]
    dsimp [prodD,ph];ring
  have transform :
      (∑x∈s,A x*Score5DSW.renorm (prodD x) i*Score5DSW.undo (prodD x) h)=
       (∑v∈range N,∑w∈range N,ph v w*Z v w)/((N:ℂ)^2*(Fintype.card K:ℂ)^(i+h)) := by
    calc
      _ = ∑x∈s,(∑v∈range N,∑w∈range N,A x*(ph v w*marks (Score5Weights.g B (z^v) (z^w)) x))/
           ((N:ℂ)^2*(Fintype.card K:ℂ)^(i+h)) := by
        apply sum_congr rfl;intro x hx
        rw [mul_assoc,←hg x hx,mul_div_assoc',mul_sum]
        simp_rw [mul_sum,he x hx]
      _ = _ := by
        rw [←Finset.sum_div]
        congr 1
        rw [sum_comm (s:=s) (t:=range N)]
        apply sum_congr rfl;intro v _
        rw [sum_comm (s:=s) (t:=range N)]
        apply sum_congr rfl;intro w _
        dsimp [Z]
        rw [mul_sum];apply sum_congr rfl;intro x _;ring
  have hterm (v w:ℕ) : ‖ph v w*Z v w‖≤U := by
    simpa [ph,norm_mul,norm_pow,norm_inv,hz,Z] using hU (z^v) (z^w)
        (by simp [norm_pow,hz]) (by simp [norm_pow,hz])
  have hsum : ‖∑v∈range N,∑w∈range N,ph v w*Z v w‖ ≤ (N:ℝ)^2*U := by
    calc
      _ ≤ ∑v∈range N,‖∑w∈range N,ph v w*Z v w‖ := norm_sum_le _ _
      _ ≤ ∑v∈range N,∑_w∈range N,U := by
        apply sum_le_sum;intro v _
        exact (norm_sum_le _ _).trans (sum_le_sum fun w _=>hterm v w)
      _ = _ := by simp [sq,mul_assoc]
  rw [transform,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  have hn:(0:ℝ)<N:=by exact_mod_cast hN
  have hq:(0:ℝ)<Fintype.card K:=by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn) (pow_pos hq _)) (pow_pos hq _)]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right hsum (pow_pos hq (i+h)).le


theorem weighted_coprime_grid_bound (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H j r B i h:ℕ)
  (ds:Multiset ℕ) (hi:i≤B) (Kbound:ℝ)
  (hK:∀z z':ℂ,‖z‖=1→‖z'‖=1→
   ‖∑x∈Score5Actual.rows K a H, Score5Actual.wt f b H ds x * Score5Shell.infinityIndicator x a H j *
     Score5DSW.summed ψ (prodD x) (num4 x) r * marks (Score5Weights.g B z z') x‖ /
        (Fintype.card K:ℝ)^(4*(a+H)) ≤ Kbound):
   ‖∑x∈Score5Actual.rows K a H, Score5Actual.wt f b H ds x * Score5Shell.infinityIndicator x a H j *
     Score5DSW.summed ψ (prodD x) (num4 x) r * Score5DSW.renorm (prodD x) i *
     Score5DSW.undo (prodD x) h‖ /(Fintype.card K:ℝ)^(4*(a+H)) ≤ Kbound/(Fintype.card K:ℝ)^(i+h) := by
  classical
  let q:ℝ:=Fintype.card K
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos
  have hm (x:Rows K) (hx:x∈Score5Actual.rows K a H) (k:Fin 4) : (x k).1.Monic :=
      (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 k)).1).1
  have hcp (x:Rows K) (hx:x∈Score5Actual.rows K a H) := (mem_filter.mp hx).2
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  rw [div_mul_eq_mul_div]
  exact grid_bound (Score5Actual.rows K a H) _ hm hcp B i h hi
    (Kbound*q^(4*(a+H))) (fun z z' hz hz' => (div_le_iff₀ (pow_pos hq _)).mp (hK z z' hz hz'))
end GridKernel3
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MarkerRef
namespace BreachPort
section
-- MarkerRef

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 900000 in

theorem Score5Ref.DswRowMomentSeparation : (by
  classical
  exact ∀ (n : ℕ) (m : ℕ → ℂ) (ζ : ℂ), 1 ≤ n →
    IsPrimitiveRoot ζ (2*n+1) → (∀ k ∈ Finset.Icc 1 n, ‖m k‖ ≤ 1) →
    ∃ p : ℕ → ℝ, (∑ i ∈ Finset.range (2*n+1), p i) = 1 ∧
      (∀ i ∈ Finset.range (2*n+1), 1 / (2 * (2 * (n : ℝ) + 1)) ≤ p i) ∧
      ∀ k ∈ Finset.Icc 1 n, (∑ i ∈ Finset.range (2*n+1), (p i : ℂ) * (5 * ζ ^ i) ^ k) = m k) := by
  intro n m ζ hn hz hm
  let N := 2*n+1
  have hn' : 0 < (N : ℝ) := by unfold N; positivity
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by unfold N; omega)
  have hζ : ‖ζ‖ = 1 := hz.norm'_eq_one (by omega)
  let J := Icc 1 n
  let t (j : ℕ) := m j / 5^j
  let c (i : ℕ) := ∑ j ∈ J, t j * (conj (ζ^j))^i
  let p (i : ℕ) := (1 + 2*(c i).re) / (N : ℝ)
  have hp (i : ℕ) : (p i : ℂ) = (1 + (c i + conj (c i))) / N := by
    rw [Complex.add_conj]
    simp [p]
  have ortho (x : ℂ) (hx : x^N = 1) :
      ∑ i ∈ range N, x^i = if x = 1 then (N : ℂ) else 0 := by
    split
    · subst x; simp
    · rename_i h
      rw [geom_sum_eq h, hx, sub_self, zero_div]
  have hpow (l : ℕ) : (ζ^l)^N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show ζ^N = 1 from hz.pow_eq_one, one_pow]
  have hu (l : ℕ) : conj (ζ^l) * ζ^l = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ]
    simp
  have main (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range N, (p i : ℂ) * (ζ^k)^i = if k = 0 then 1 else t k := by
    have h0 : ζ^k = 1 ↔ k = 0 := by
      constructor
      · contrapose!
        intro h
        exact hz.pow_ne_one_of_pos_of_lt h (by omega)
      · rintro rfl; simp
    have term (j : ℕ) (hj : j ∈ J) :
        ∑ i ∈ range N,
          ((t j * conj (ζ^j)^i) * (ζ^k)^i + (conj (t j) * (ζ^j)^i) * (ζ^k)^i)
          = if j = k then t j * N else 0 := by
      have ⟨h1,h2⟩ := mem_Icc.mp hj
      have h1' : conj (ζ^j) * ζ^k = 1 ↔ j = k := by
        constructor
        · intro h
          have he : ζ^j = ζ^k := mul_left_cancel₀
            (show conj (ζ^j) ≠ 0 from left_ne_zero_of_mul (by rw [hu]; exact one_ne_zero))
            ((hu j).trans h.symm)
          exact hz.pow_inj (by omega) (by omega) he
        · rintro rfl; exact hu _
      have h2' : ζ^j * ζ^k ≠ 1 := by
        rw [← pow_add]
        exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      rw [sum_add_distrib]
      simp only [mul_assoc, ← mul_pow, ← mul_sum]
      rw [ortho _ (by rw [mul_pow, ← map_pow, hpow, hpow, map_one, one_mul]),
        ortho _ (by rw [mul_pow, hpow, hpow, one_mul]), ite_eq_right h2']
      simp only [h1']
      split <;> simp
    simp only [hp, div_mul_eq_mul_div, ← sum_div, add_mul, one_mul, sum_add_distrib]
    rw [ortho _ (hpow k)]
    simp only [h0]
    unfold c
    simp only [map_sum, map_mul, map_pow, starRingEnd_apply, star_star, sum_mul]
    simp only [← sum_add_distrib]
    rw [sum_comm]
    have ht := sum_congr rfl term
    simp only [starRingEnd_apply, star_pow] at ht
    rw [ht]
    simp only [sum_ite_eq', mem_Icc, J]
    by_cases h : k = 0
    · subst k; simp [hN]
    · simp [h, show 1 ≤ k by omega, hk, hN]
  refine ⟨p, ?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, N] using main 0 (by omega)
  · intro i _
    have hle : ‖c i‖ ≤ 1/4 := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ J, (1/5 : ℝ)^j := by
          apply sum_le_sum
          intro j hj
          simp only [t, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, RCLike.norm_conj,
            hζ, one_pow, mul_one, div_pow]
          exact div_le_div_of_nonneg_right (hm j hj) (by positivity)
        _ ≤ 1/4 := by
          unfold J
          rw [← Ico_add_one_right_eq_Icc]
          exact (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
            (by norm_num)).trans (by norm_num)
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hle)).1
    change 1 / (2 * (2 * (n : ℝ) + 1)) ≤ (1 + 2*(c i).re) / N
    have hcast : (N : ℝ) = 2*(n:ℝ)+1 := by simp [N]
    rw [← hcast, show (1:ℝ) / (2 * N) = 1 / 2 / N by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · intro k hk
    obtain ⟨hl,hu'⟩ := mem_Icc.mp hk
    calc
      _ = (∑ i ∈ range N, (p i : ℂ) * (ζ^k)^i) * 5^k := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_pow, ← pow_mul, ← pow_mul ζ k i, mul_comm i k]
        ring
      _ = m k := by rw [main k hu', ite_eq_right (by omega)]; exact div_mul_cancel₀ _ (by norm_num)
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LightPositive
namespace BreachPort
section
-- LightPositive
open Finset
namespace Score5Markers
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]



theorem actual_tensor_law (w : ι→ℂ) (hw : ∀p, ‖w p‖≤1) :
   ∃ (prob : (ι→Fin 9)→ℝ) (mark:(ι→Fin 9)→ι→ℂ),
     (∀ x,0≤prob x) ∧ (∑x,prob x)=1 ∧ (∀ x p,‖mark x p‖=5) ∧
     ∀ S:Fin 4→Finset ι,
       (∑ x, (prob x:ℂ)*(∏ i:Fin 4, ∏ p ∈ S i, mark x p)) =
       ∏ p, if multiplicity S p=0 then 1 else if multiplicity S p=1 then w p else 0 := by
  classical
  let z := Complex.exp (2*Real.pi*Complex.I / 9)
  have hz : IsPrimitiveRoot z 9 := Complex.isPrimitiveRoot_exp 9 (by decide)
  let m (p:ι) (k:ℕ) : ℂ := if k=1 then w p else 0
  have exist (p:ι) := Score5Ref.DswRowMomentSeparation 4 (m p) z (by decide) hz
    (fun k _ => by by_cases h:k=1 <;> simp [m,h,hw])
  choose d dsum dpos dm using exist
  let μf (p:ι) (t:Fin 9) := d p t
  let W (x:ι→Fin 9) : ℝ := ∏ p, μf p (x p)
  let M (x:ι→Fin 9) (p:ι) : ℂ := 5*z^(x p).val
  have pos (p:ι) (t:Fin 9) : 0≤μf p t := by
    exact le_trans (by norm_num) (dpos p _ (mem_range.mpr t.isLt))
  have un (p:ι) : ∑t,μf p t=1 := by
    simpa only [μf,Fin.sum_univ_eq_sum_range] using dsum p
  refine ⟨W,M,fun x=>prod_nonneg (fun p _=>pos p (x p)),?_,?_,?_⟩
  · unfold W
    rw [←Fintype.prod_sum (κ := fun _ : ι => Fin 9) μf]
    simp only [un,prod_const_one]
  · intro x p
    simp [M,norm_mul,norm_pow,hz.norm'_eq_one (by decide)]
  · intro S
    have hm (p:ι) (k:ℕ) (hk:k≤4) :
        (∑ t:Fin 9,(μf p t:ℂ)*(5*z^t.val)^k) =
         if k=0 then 1 else if k=1 then w p else 0 := by
      by_cases h0:k=0
      · subst k
        simp only [pow_zero,mul_one,←Complex.ofReal_sum,un,Complex.ofReal_one]; simp
      · have dk := dm p k (mem_Icc.mpr ⟨by omega,hk⟩)
        rw [if_neg h0]
        change (∑ t:Fin 9, (d p t:ℂ)*(5*z^(t:ℕ))^k) = _
        rw [Fin.sum_univ_eq_sum_range (fun t:ℕ=>(d p t:ℂ)*(5*z^t)^k) 9]
        exact dk
    simpa only [W,M,Complex.ofReal_prod] using
      four_row_tensor S (fun (p:ι) (t:Fin 9) => (μf p t:ℂ)) (fun _ (t:Fin 9)=>5*z^t.val) w hm
end
end Score5Markers
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.PrimePool
namespace BreachPort
section
-- PrimePool
open Finset Polynomial
namespace Score5Pool
noncomputable section
open scoped Classical
variable {α:Type} [DecidableEq α]
def dis (S:Fin 4→Finset α) := ∀ i j:Fin 4,i≠j → Disjoint (S i) (S j)
def restricted (U:Finset α) (S:Fin 4→Finset α) (i:Fin 4) : Finset U := (S i).subtype (·∈U)
theorem restrict_iff (U:Finset α) (S:Fin 4→Finset α) (hS:∀i,S i⊆U) :
    Score5Markers.distinctRows (restricted U S) ↔ dis S := by
  constructor
  · intro h i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hu := hS i hp
    let a:U := ⟨p,hu⟩
    exact Finset.disjoint_left.mp (h i j hij) (show a∈restricted U S i by simpa [a,restricted] using hp)
      (show a∈restricted U S j by simpa [a,restricted] using hq)
  · intro h i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp (h i j hij) (show p.val∈S i by simpa [restricted] using hp)
      (show p.val∈S j by simpa [restricted] using hq)
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def pool (a:ℕ) := (Mi.M K a).biUnion Score5Weighted.supp
theorem in_pool {a:ℕ} {A:K[X]} (h:A∈Mi.M K a) : Score5Weighted.supp A ⊆ pool (K:=K) a := by
  intro p hp;exact mem_biUnion.mpr ⟨A,h,hp⟩
theorem dis_eq (A:Fin 4→K[X]) (hA:∀i,A i≠0) :
    dis (fun i=>Score5Weighted.supp (A i)) ↔ ∀i j:Fin 4,i≠j→IsCoprime (A i) (A j) := by
  exact forall_congr' (fun i => forall_congr' (fun j=> forall_congr' (fun _ => Score5Markers.poly_disjoint_iff _ _ (hA i) (hA j))))
end
end Score5Pool
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeightedLaw
namespace BreachPort
section
-- WeightedLaw
open Finset Score5Markers
namespace Score5Pool
noncomputable section
open scoped Classical
variable {α:Type} [Fintype α] [DecidableEq α]
def rowProd (S:Fin 4→Finset α) (w:α→ℂ) := ∏ i:Fin 4,∏p∈S i,w p
theorem rowProd_mul (S:Fin 4→Finset α) (u v:α→ℂ) :
    rowProd S (fun p=>u p*v p)=rowProd S u*rowProd S v := by
  simp only [rowProd,prod_mul_distrib]


theorem positive_law {C:ℝ} (hC:0<C) (w:α→ℂ) (hw:∀p,‖w p‖≤C) :
   ∃ (μ:(α→Fin 9)→ℝ) (G:(α→Fin 9)→α→ℂ),
     (∀ x,0≤μ x) ∧ (∑x,μ x)=1 ∧ (∀ x p,‖G x p‖≤5*C) ∧
     ∀S:Fin 4→Finset α, (∑ x,(μ x:ℂ)*rowProd S (G x)) =
        if distinctRows S then rowProd S w else 0 := by
  let v (p:α) : ℂ := w p/(C:ℂ)
  have hv (p) : ‖v p‖≤1 := by
    change ‖w p/(C:ℂ)‖≤1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,div_le_one hC]
    exact hw p
  obtain ⟨μ,M,hpos,hs,hn,he⟩ := actual_tensor_law v hv
  let c : α→ℂ := fun _=>C
  refine ⟨μ,fun x p=>c p*M x p,hpos,hs,?_,?_⟩
  · intro x p;rw [norm_mul,hn];simp [c,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,mul_comm]
  · intro S
    simp_rw [rowProd_mul S c]
    calc
      (∑x, (μ x:ℂ)*(rowProd S c*rowProd S (M x))) =
          rowProd S c*∑x,(μ x:ℂ)*rowProd S (M x) := by
             rw [mul_sum];apply sum_congr rfl;intro x _;ring
      _ = _ := by
        change rowProd S c * (∑x,(μ x:ℂ)*(∏i:Fin 4,∏p∈S i,M x p))=_
        rw [he S,exact_selector]
        by_cases hd:distinctRows S
        · simp only [hd,ite_true]
          change rowProd S c*rowProd S v = rowProd S w
          rw [←rowProd_mul]
          have hvw : (fun p => c p*v p)=w := by
            funext p;dsimp [c,v];field_simp [show (C:ℂ)≠0 by exact_mod_cast hC.ne']
          rw [hvw]
        · simp [hd]
end
end Score5Pool
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeMark
namespace BreachPort
section
-- CoprimeMark
open Finset Polynomial DSWWeak Score5Markers Score5Shell
namespace Score5Mark
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
abbrev allRows (K:Type) [Field K] [Fintype K] [DecidableEq K] (a H:ℕ) :=
  Fintype.piFinset (fun _:Fin 4=>Seat6Partition.rows K a H)
theorem row_law (a H:ℕ) {C:ℝ} (hC:0<C) (g:K[X]→ℂ) (hg:∀p,‖g p‖≤C) :
    let U:=Score5Pool.pool (K:=K) a
    ∃ (μ:(U→Fin 9)→ℝ) (G:(U→Fin 9)→K[X]→ℂ), (∀y,0≤μ y) ∧ (∑y,μ y)=1 ∧
     (∀ y p, ‖G y p‖≤5*C) ∧ ∀x∈allRows K a H,(∑y,(μ y:ℂ)*marks (G y) x)=
        if DSWSharedReal.pairwise x then marks g x else 0 := by
  intro U
  obtain ⟨μ,M,hpos,hun,hn,he⟩:=Score5Pool.positive_law hC (fun p:U=>g p) (fun p=>hg p)
  let G (y:U→Fin 9) (p:K[X]) : ℂ := if hp:p∈U then M y ⟨p,hp⟩ else 0
  refine ⟨μ,G,hpos,hun,?_,?_⟩
  · intro y p;dsimp [G];split
    · exact hn _ _
    · simpa using (show 0≤5*C by positivity)
  · intro x hx
    let S (i:Fin 4) := Score5Weighted.supp (x i).1
    have hm (i) := (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
    have hs (i):S i⊆U:=Score5Pool.in_pool (hm i)
    have hd : Score5Markers.distinctRows (Score5Pool.restricted U S) ↔ DSWSharedReal.pairwise x :=
      (Score5Pool.restrict_iff U S hs).trans (Score5Pool.dis_eq (fun i=>(x i).1) (fun i=>(Mi.miff.mp (hm i)).1.ne_zero))
    have H (z:K[X]→ℂ) : Score5Pool.rowProd (Score5Pool.restricted U S) (fun p=>z p.val)=marks z x := by
      unfold Score5Pool.rowProd marks
      apply prod_congr rfl;intro i _
      exact Finset.prod_subtype_of_mem z (hs i)
    have hg0 (y) : (fun p:U=>G y p.val)=M y := by funext p;simp [G,p.property]
    have hM (y):Score5Pool.rowProd (Score5Pool.restricted U S) (M y) = marks (G y) x := by
      rw [←hg0];exact H (G y)
    simpa only [hM,H,hd] using he (Score5Pool.restricted U S)

def Z (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) (x:Rows K):ℂ :=
   if window (prodD x) (X^(a-H)*num4 x) j then
       wt4 (rowweight f b H ds) x*cfreq ψ r (prodD x) (num4 x) else 0
theorem marked_sum (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
    ∑x∈allRows K a H,Z ψ f b a H ds r j x*marks g x=markedKernel ψ f g b a H ds r j := by
  apply sum_congr rfl;intro x _
  dsimp [Z];split_ifs <;> ring

theorem filtered_bound {C:ℝ} (hC:0<C) (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t)
    (hn:∀s,‖ψ s‖=1) (hne:∃s,ψ s≠1) (f g:K[X]→ℂ) (b:K→ℂ)
    (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) (hf:∀p,‖f p‖≤1) (hg:∀p,‖g p‖≤C) (M:ℝ)
    (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1) → DSWMain.K4 ψ F b a H ds r j ≤ M):
    ‖∑x∈Score5Actual.rows K a H,Z ψ f b a H ds r j x*marks g x‖ /
    (Fintype.card K:ℝ)^(4*(a+H)+r) ≤ (5*C)^(4*ds.card)*M := by
  let U:=Score5Pool.pool (K:=K) a
  obtain ⟨μ,G,hpos,hm,hg',he⟩:=row_law a H hC g hg
  let F:=Z ψ f b a H ds r j
  let Y (y:U→Fin 9):=markedKernel ψ f (G y) b a H ds r j
  have hh : (∑x∈Score5Actual.rows K a H,F x*marks g x) = ∑y,(μ y:ℂ)*Y y := by
    change (∑x∈(allRows K a H).filter DSWSharedReal.pairwise,F x*marks g x)=_
    rw [sum_filter]
    calc
      _ = ∑x∈allRows K a H,∑y,(μ y:ℂ)*(F x*marks (G y) x) := by
        apply sum_congr rfl;intro x hx
        calc
          _ = F x*(∑y,(μ y:ℂ)*marks (G y) x) := by rw [he x hx];split_ifs <;> simp
          _ = _ := by rw [mul_sum];apply sum_congr rfl;intros;ring
      _ = _ := by rw [sum_comm];apply sum_congr rfl;intro y _;rw [←mul_sum,marked_sum]
  change ‖∑x∈Score5Actual.rows K a H,F x*marks g x‖ / _ ≤ _
  rw [hh]
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r)
  have hq:0<Q:=pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hY (y):‖Y y‖≤(5*C)^(4*ds.card)*M*Q := by
    apply (div_le_iff₀ hq).mp
    exact mixed_kernel_bound (by positivity : 0<5*C) ψ ha hn hne f (G y) b a H ds r j hf (fun p _=>hg' y p) M hK
  apply (div_le_iff₀ hq).mpr
  calc
   _ ≤ ∑ y,‖(μ y:ℂ)*Y y‖ := norm_sum_le _ _
   _ ≤ ∑ y,μ y*((5*C)^(4*ds.card)*M*Q) := by
     apply sum_le_sum;intro y _
     rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos y)]
     exact mul_le_mul_of_nonneg_left (hY y) (hpos y)
   _ = _ := by rw [←sum_mul, hm,one_mul]
end
end Score5Mark
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.OneFrequency
namespace BreachPort
section
-- OneFrequency
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Mark
namespace Score5Actual
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem active_degrees (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K)
    (hw:wt f b H ds x≠0) (i:Fin 4) (p:K[X]) (hp:p∈Score5Weighted.supp (x i).1) :
    p.natDegree∈ds := by
  by_contra hn
  have h0 : rowweight f b H ds (x i)=0 := by
    unfold rowweight
    apply if_neg;intro h
    apply hn;rw [←h.2.2];exact Multiset.mem_map.mpr ⟨p,Multiset.mem_toFinset.mp hp,rfl⟩
  apply hw
  unfold wt wt4
  apply prod_eq_zero (mem_univ i)
  simp [pick4,h0]
theorem single_frequency (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H B r j:ℕ) (ds:Multiset ℕ)
    (z z':ℂ) (C M:ℝ) (hC:0<C) (hf:∀p,‖f p‖≤1)
    (hg:∀p:K[X],p.natDegree∈ds→‖Score5Weights.g B z z' p‖≤C)
    (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1)→DSWMain.K4 ψ F b a H ds r j≤M) :
    ‖∑x∈rows K a H,wt f b H ds x*infinityIndicator x a H j*
       Score5DSW.summed ψ (prodD x) (num4 x) r*marks (Score5Weights.g B z z') x‖ /
       (Fintype.card K:ℝ)^(4*(a+H)) ≤ (5*C)^(4*ds.card)*M := by
  let g:=Score5Weights.g (K:=K) B z z'
  let g0 (p:K[X]):ℂ:=if p.natDegree∈ds then g p else 0
  have hg0 (p:K[X]):‖g0 p‖≤C := by dsimp [g0];split_ifs with hp;exact hg p hp;simpa using hC.le
  have h:=filtered_bound hC ψ ha hn hne f g0 b a H ds r j hf hg0 M hK
  let q:ℝ:=Fintype.card K
  have hterm (x:Rows K):
      wt f b H ds x*infinityIndicator x a H j*Score5DSW.summed ψ (prodD x) (num4 x) r*marks g x =
      (Z ψ f b a H ds r j x*marks g0 x)/(Fintype.card K:ℂ)^r := by
    by_cases hw:wt f b H ds x=0
    · simp only [wt] at hw
      simp [wt,hw,Z]
    · have he : marks g0 x=marks g x := by
        apply prod_congr rfl;intro i _
        apply prod_congr rfl;intro p hp
        exact if_pos (active_degrees f b H ds x hw i p hp)
      rw [he]
      simp only [Z,wt,infinityIndicator,Score5DSW.summed,cfreq]
      split_ifs <;> ring
  change ‖∑x∈rows K a H,wt f b H ds x*infinityIndicator x a H j*
       Score5DSW.summed ψ (prodD x) (num4 x) r*marks g x‖ / _ ≤ _
  simp_rw [hterm]
  rw [←sum_div,norm_div,norm_pow,Complex.norm_natCast,div_div,mul_comm ((Fintype.card K:ℝ)^r),←pow_add]
  exact h
end
end Score5Actual
end
end BreachPort
