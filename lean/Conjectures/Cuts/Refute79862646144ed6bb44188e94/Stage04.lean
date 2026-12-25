import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage03
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

section ArchiveConfinement
section PartMaximal

noncomputable section
open Finset
namespace PeresOne.Walk
variable {D : Type*} (ξ : D → ℂ) {n : ℕ}

def position (w : Fin n → D) (j : ℕ) : ℂ :=
  ∑ i, if i.val < j then ξ (w i) else 0

@[simp] theorem position_zero (w : Fin n → D) : position ξ w 0 = 0 := by
  simp [position]

theorem position_succ (w : Fin (n+1) → D) (j : ℕ) :
    position ξ w (j+1) = ξ (w 0) + position ξ (Fin.tail w) j := by
  simp [position,Fin.sum_univ_succ,Fin.tail]

def hit (R : ℝ) (x : ℂ) (w : Fin n → D) : Prop :=
  ∃ j ≤ n, R^2 ≤ Complex.normSq (x + position ξ w j)

theorem hit_cons {R : ℝ} {x : ℂ} (hx : Complex.normSq x < R^2)
    (d : D) (w : Fin n → D) :
    hit ξ R x (Fin.cons d w) ↔ hit ξ R (x + ξ d) w := by
  constructor
  · rintro ⟨_|j,hj,h⟩
    · simp only [position_zero,add_zero] at h
      exact (hx.not_ge h).elim
    · refine ⟨j,Nat.le_of_succ_le_succ hj,?_⟩
      simpa only [position_succ,Fin.cons_zero,Fin.tail_cons,add_assoc] using h
  · rintro ⟨j,hj,h⟩
    refine ⟨j+1,Nat.succ_le_succ hj,?_⟩
    simpa only [position_succ,Fin.cons_zero,Fin.tail_cons,add_assoc] using h

variable [Fintype D] {h : ℝ}
theorem second_moment (hz : ∑ d, ξ d = 0) (hs : ∀ d, Complex.normSq (ξ d) ≤ h^2)
    (x : ℂ) :
    ∑ d, Complex.normSq (x + ξ d) ≤ Fintype.card D * (Complex.normSq x + h^2) := by
  have he : ∑ d, (x * (starRingEnd ℂ) (ξ d)).re = 0 := by
    rw [←Complex.re_sum,←mul_sum,←map_sum,hz,map_zero,mul_zero,Complex.zero_re]
  simp_rw [Complex.normSq_add]
  rw [sum_add_distrib,←mul_sum,he,mul_zero,add_zero]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using (sum_le_sum (s := (univ : Finset D)) fun d _ => add_le_add_right (hs d) (Complex.normSq x))

theorem hit_count (hz : ∑ d, ξ d = 0) (hs : ∀ d, Complex.normSq (ξ d) ≤ h^2)
    (R : ℝ) (n : ℕ) (x : ℂ) :
    R^2 * ∑ w : Fin n → D, yes (hit ξ R x w) ≤
      (Fintype.card D : ℝ)^n * (Complex.normSq x + n * h^2) := by
  induction n generalizing x with
  | zero =>
    have he (w : Fin 0 → D) : hit ξ R x w ↔ R^2 ≤ Complex.normSq x := by
      simp [hit]
    simp [yes,he]
    split
    · simpa
    · simpa using Complex.normSq_nonneg x
  | succ n ih =>
    by_cases hx : R^2 ≤ Complex.normSq x
    · have he (w : Fin (n+1) → D) : hit ξ R x w :=
        ⟨0,Nat.zero_le _,by simpa using hx⟩
      simp only [yes,he,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one,
        Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_right (by positivity)))
        (by positivity)
    · rw [Network.Driver.cons_sum,mul_sum]
      have ht (d : D) (w : Fin n → D) :
          yes (hit ξ R x (Fin.cons d w)) = yes (hit ξ R (x+ξ d) w) :=
        congrArg yes (propext (hit_cons ξ (lt_of_not_ge hx) d w))
      simp_rw [ht]
      refine le_trans (sum_le_sum (s := (univ : Finset D)) fun d _ => ih (x+ξ d)) ?_
      rw [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (second_moment ξ hz hs x) _) (by positivity)) ?_
      push_cast
      exact le_of_eq (by ring)

end PeresOne.Walk
end
end PartMaximal

section PartExitCost

noncomputable section
open Finset
namespace PeresOne

theorem avg_pair_union {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) (p : Ω → Prop) :
    average (S ×ˢ S) (fun w => yes (p w.1 ∨ p w.2)) ≤ 2 * average S (fun w => yes (p w)) := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  refine le_trans (average_mono _ (g := fun w => yes (p w.1) + yes (p w.2)) ?_) ?_
  · intro w _
    exact yes_le_add (yes_nonneg _) fun hp hn => by simp [yes,hp.resolve_right hn]
  simp only [average,sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,card_product,
    Nat.cast_mul]
  apply le_of_eq
  field_simp
  ring

theorem yes_mono {p q : Prop} (h : p → q) : yes p ≤ yes q := by
  by_cases hp : p
  · simp [yes,hp,h hp]
  · simpa [yes,hp] using yes_nonneg q

namespace Network.Model.Experiment

variable {J : Type*} [Fintype J] {M : Model J ℂ} (E : M.Experiment)
    (ξ : E.D → ℂ) {h R : ℝ}

theorem single_cost (hz : ∑ d, ξ d = 0) (hs : ∀ d, Complex.normSq (ξ d) ≤ h^2)
    (hr : 0 < R) (he : ∀ w ∈ E.paths, E.escape w → Walk.hit ξ R 0 w.2) :
    average E.paths (fun w => yes (E.escape w)) ≤ E.n * h^2 / R^2 := by
  refine le_trans (average_mono E.paths (g := fun w => yes (Walk.hit ξ R 0 w.2))
    fun w hw => yes_mono (he w hw)) ?_
  rw [average,div_le_div_iff₀ (by exact_mod_cast (card_pos.mpr E.exists_word) :
    0 < (E.paths.card : ℝ)) (by positivity)]
  simp only [paths,Driver.choices,sum_product,sum_const,nsmul_eq_mul,card_product,card_univ,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hb := Walk.hit_count ξ hz hs R E.n 0
  rw [Complex.normSq_zero,zero_add] at hb
  convert mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg E.U.card : 0 ≤ (E.U.card:ℝ))
    using 1 <;> ring

theorem cost_bound (hz : ∑ d, ξ d = 0) (hs : ∀ d, Complex.normSq (ξ d) ≤ h^2)
    (hr : 0 < R) (he : ∀ w ∈ E.paths, E.escape w → Walk.hit ξ R 0 w.2) :
    E.cost ≤ 2 * (E.n * h^2 / R^2) :=
  (avg_pair_union E.paths E.exists_word E.escape).trans
    (mul_le_mul_of_nonneg_left (E.single_cost ξ hz hs hr he) (by norm_num))

end Network.Model.Experiment
end PeresOne
end
end PartExitCost

section PartSurvival

noncomputable section
open Finset
namespace PeresOne.Network
open Walk
variable {I V D : Type*} [Fintype D] {G : Network I V} [DecidableEq V]
  {P : G.Driver D} {site : V → ℂ} {ξ : D → ℂ} {good : ℂ → Prop}

namespace Driver

def Embeds (P : G.Driver D) (site : V → ℂ) (ξ : D → ℂ) (good : ℂ → Prop) :=
  ∀ x d, good (site x + ξ d) → P.live x d ∧ site (P.go x d) = site x + ξ d

theorem trail_embeds (hl : P.Embeds site ξ good) (n : ℕ) (w : Fin n → D)
    (k : ℕ) (x : V) (S : Finset V)
    (hg : ∀ j ≤ n, good (site x + position ξ w j)) :
    ∃ T, ∃ γ : ℕ → V, P.trail n k x S w = some T ∧ γ 0 = x ∧
      (∀ j ≤ n, site (γ j) = site x + position ξ w j) ∧
      (∀ v, v ∈ T ↔ v ∈ S ∨ ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ j ≤ n ∧ γ j = v) := by
  induction n generalizing k x S with
  | zero =>
    refine ⟨S,fun _ => x,by rw [trail],rfl,?_,?_⟩
    · simp [position]
    · intro v
      simp
  | succ n ih =>
    have h1 := hg 1 (by omega)
    rw [position_succ,position_zero,add_zero] at h1
    obtain ⟨hd,hd'⟩ := hl x (w 0) h1
    have hnext (j : ℕ) (hj : j ≤ n) :
        good (site (P.go x (w 0)) + position ξ (Fin.tail w) j) := by
      simpa only [position_succ,hd',add_assoc] using hg (j+1) (by omega)
    obtain ⟨T,γ,hT,hγ,hp,hm⟩ := ih (Fin.tail w) (k-1) _ (P.collect x (w 0) S k) hnext
    let β : ℕ → V := fun j => match j with | 0 => x | i+1 => γ i
    refine ⟨T,β,?_,rfl,?_,?_⟩
    · rw [trail,ite_eq_left hd,hT]
    · rintro (_|j) hj
      · simp [β]
      · change site (γ j) = _
        rw [hp j (by omega),hd',position_succ,add_assoc]
    · intro v
      rw [hm]
      constructor
      · rintro (hv|⟨j,hj,hk,hn,hv⟩)
        · unfold collect at hv
          split at hv
          · exact Or.inl hv
          · rcases mem_insert.mp hv with he|he
            · exact Or.inr ⟨1,by omega,by omega,by omega,hγ.trans he.symm⟩
            · exact Or.inl he
        · exact Or.inr ⟨j+1,by omega,by omega,by omega,hv⟩
      · rintro (hv|⟨_|j,hs,hk,hn,hv⟩)
        · exact Or.inl (by unfold collect; split; exact hv; exact mem_insert_of_mem hv)
        · omega
        · change γ j = v at hv
          by_cases hj : j = 0
          · subst j
            left
            rw [collect,ite_eq_right (by omega : k ≠ 0)]
            exact mem_insert.mpr (Or.inl (hv.symm.trans hγ))
          · exact Or.inr ⟨j,by omega,by omega,by omega,hv⟩

theorem prefix_embeds (hl : P.Embeds site ξ good) {n k : ℕ} (hk : k ≤ n)
    (w : Input V D n) (hg : ∀ j ≤ n, good (site w.1 + position ξ w.2 j)) :
    ∃ T, ∃ γ : ℕ → V, P.outcome k w = some T ∧
      (∀ j ≤ k, site (γ j) = site w.1 + position ξ w.2 j) ∧
      (∀ v, v ∈ T ↔ ∃ j ≤ k, γ j = v) := by
  obtain ⟨T,γ,hT,hγ,hp,hm⟩ :=
    trail_embeds hl n w.2 k w.1 {w.1} hg
  refine ⟨T,γ,hT,fun j hj => hp j (hj.trans hk),?_⟩
  intro v
  rw [hm,mem_singleton]
  constructor
  · rintro (hv|⟨j,_,hj,_,hv⟩)
    · exact ⟨0,by omega,hγ.trans hv.symm⟩
    · exact ⟨j,hj,hv⟩
  · rintro ⟨j,hj,hv⟩
    by_cases h : j = 0
    · subst j
      exact Or.inl (hv.symm.trans hγ)
    · exact Or.inr ⟨j,by omega,hj,hj.trans hk,hv⟩

end Driver
end PeresOne.Network
end
end PartSurvival

section PartChain

noncomputable section
open Finset
namespace PeresOne
namespace Walk
variable {D : Type*} {ξ : D → ℂ} {h : ℝ}

theorem position_step (hs : ∀ d, ‖ξ d‖ ≤ h) (n : ℕ) (w : Fin n → D)
    (j : ℕ) (hj : j < n) : dist (position ξ w j) (position ξ w (j+1)) ≤ h := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simpa [position_succ] using hs (w 0)
    | succ j =>
      rw [position_succ,position_succ,dist_add_left]
      exact ih (Fin.tail w) j (by omega)
end Walk

namespace Network
variable {I V : Type*} {site : V → ℂ} {h d : ℝ} {S : Finset V}

def LongChain (site : V → ℂ) (h d : ℝ) (S : Finset V) : Prop :=
  (∃ γ : ℕ → V, ∃ k : ℕ, (∀ v, v ∈ S ↔ ∃ j ≤ k, γ j = v) ∧
    (∀ j < k, dist (site (γ j)) (site (γ (j+1))) ≤ h)) ∧
  (∃ x ∈ S, ∃ y ∈ S, d ≤ dist (site x) (site y))

theorem LongChain.joins (hs : LongChain site h d S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ γ : ℕ → V, ∃ L : ℕ, γ 0 = x ∧ γ L = y ∧ (∀ j ≤ L, γ j ∈ S) ∧
      (∀ j < L, dist (site (γ j)) (site (γ (j+1))) ≤ h) := by
  obtain ⟨γ,k,hm,hstep⟩ := hs.1
  obtain ⟨i,hi,rfl⟩ := (hm x).mp hx
  obtain ⟨j,hj,rfl⟩ := (hm y).mp hy
  by_cases he : i ≤ j
  · refine ⟨fun l => γ (i+l),j-i,by simp,by simp [Nat.add_sub_of_le he],?_,?_⟩
    · intro l hl
      exact (hm _).mpr ⟨i+l,by omega,rfl⟩
    · exact fun l hl => hstep (i+l) (by omega)
  · refine ⟨fun l => γ (i-l),i-j,by simp,by simp only [Nat.sub_sub_self (by omega : j ≤ i)],?_,?_⟩
    · intro l hl
      exact (hm _).mpr ⟨i-l,by omega,rfl⟩
    · intro l hl
      rw [dist_comm]
      simpa only [show i-(l+1)+1 = i-l by omega] using hstep (i-(l+1)) (by omega)

theorem LongChain.distant (hs : LongChain site h d S) (z : ℂ) :
    ∃ y ∈ S, d/2 ≤ dist z (site y) := by
  obtain ⟨x,hx,y,hy,hd⟩ := hs.2
  by_cases he : d/2 ≤ dist z (site x)
  · exact ⟨x,hx,he⟩
  · refine ⟨y,hy,?_⟩
    have hh := hd.trans (dist_triangle (site x) z (site y))
    rw [dist_comm (site x)] at hh
    linarith

variable {G : Network I V} {m : ℕ} {c : ℝ}

theorem LongChain.spans (hs : LongChain site h d S) (C : G.Chart m c)
    (hc : C.point 0 0 ∈ S)
    (hnear : ∀ x y, dist (site x) (site y) ≤ h → C.depth y ≤ C.depth x + 1)
    (hfar : ∀ x, d/2 ≤ dist (site (C.point 0 0)) (site x) → m ≤ C.depth x) :
    C.Spans S := by
  obtain ⟨y,hy,hd⟩ := hs.distant (site (C.point 0 0))
  obtain ⟨γ,L,h₀,hL,hm,hstep⟩ := hs.joins hc hy
  exact ⟨γ,L,h₀,hL.symm ▸ hfar y hd,hm,fun j hj => hnear _ _ (hstep j hj)⟩

theorem squareTests_of_chains {J : Type*} [Fintype V] (W : Windows J V)
    {A : Set (Finset V)} {level : J → ℕ} {B : ℝ}
    (hs : ∀ S ∈ A, LongChain site h d S)
    (hc : ∀ i j, i ∈ W.sites j → ∃ m : ℕ, ∃ C : G.Chart m (1/5),
      C.point 0 0 = i ∧
      (∀ x y, dist (site x) (site y) ≤ h → C.depth y ≤ C.depth x + 1) ∧
      (∀ x, d/2 ≤ dist (site (C.point 0 0)) (site x) → m ≤ C.depth x) ∧
      Nonempty (C.Smoothing (W.k j) (level j) B)) : G.SquareTests W A level B := by
  intro S hS i hi j hj
  obtain ⟨m,C,he,hstep,hfar,hsm⟩ := hc i j hj
  exact ⟨m,C,(hs _ hS).spans C (he.symm ▸ hi) hstep hfar,hsm⟩

end Network
end PeresOne
end
end PartChain

section PartOnGrid

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

open Walk
namespace Experiment
variable (E : M.Experiment) {K : Set (Set ℂ)} {r d : ℝ}

structure Confined (d r : ℝ) (t : ℕ) where
  site : M.V → ℂ
  ξ : E.D → ℂ
  good : ℂ → Prop
  R : ℝ
  h : ℝ
  radius : 0 < R
  step : 0 ≤ h
  centered : ∑ a, ξ a = 0
  size : ∀ a, ‖ξ a‖ ≤ h
  rule : E.driver.Embeds site ξ good
  starts : ∀ x ∈ E.U, ∀ z, ‖z‖ < R → good (site x + z)
  cutoff : ∀ w ∈ E.paths, E.escape w ↔ hit ξ R 0 w.2
  time : E.k ≤ E.n
  record : ∀ w ∈ E.paths, ∀ i : Fin t, ∃ j ≤ E.k,
    E.record t w i = site w.1 + position ξ w.2 j
  near : ∀ v z, dist z (site v) < r → M.near v z
  accept : ∀ S, LongChain site h d S → S ∈ M.D

variable {E} {t : ℕ} (L : E.Confined d r t)

theorem Confined.cost :
    E.cost ≤ 2 * (E.n * L.h^2 / L.R^2) := by
  refine E.cost_bound L.ξ L.centered ?_ L.radius fun w hw => (L.cutoff w hw).mp
  intro a
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.size a) 2

include L in
theorem Confined.valid
    (hK : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, d + 2*r ≤ dist x y) : E.Valid K r t := by
  intro w hw he C hC hclose
  have hg (j : ℕ) (hj : j ≤ E.n) : L.good (L.site w.1 + position L.ξ w.2 j) := by
    refine L.starts _ (mem_product.mp hw).1 _ ?_
    by_contra! hh
    apply he
    apply (L.cutoff w hw).mpr
    refine ⟨j,hj,?_⟩
    rw [zero_add,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ L.radius.le hh 2
  obtain ⟨S,γ,hS,hp,hm⟩ := Driver.prefix_embeds L.rule L.time w hg
  have hc (x : ℂ) (hx : x ∈ C) : ∃ v ∈ S, dist x (L.site v) < r := by
    obtain ⟨i,hi⟩ := hclose x hx
    obtain ⟨j,hj,he'⟩ := L.record w hw i
    refine ⟨γ j,(hm _).mpr ⟨j,hj,rfl⟩,?_⟩
    rw [hp j hj,←he']
    exact hi
  refine ⟨S,hS,L.accept S ⟨⟨γ,E.k,hm,?_⟩,?_⟩,?_⟩
  · intro j hj
    rw [hp j hj.le,hp (j+1) hj,dist_add_left]
    exact position_step L.size _ _ _ (hj.trans_le L.time)
  · obtain ⟨x,hx,y,hy,hxy⟩ := hK C hC
    obtain ⟨u,hu,hu'⟩ := hc x hx
    obtain ⟨v,hv,hv'⟩ := hc y hy
    refine ⟨u,hu,v,hv,?_⟩
    rw [dist_comm y] at hv'
    linarith only [hxy,hu',hv',dist_triangle x (L.site u) y,
      dist_triangle (L.site u) (L.site v) y]
  · intro x hx
    obtain ⟨v,hv,hd⟩ := hc x hx
    exact ⟨v,hv,L.near _ _ hd⟩

end Experiment

end Model
end PeresOne.Network
end
end PartOnGrid

section PartSeedEstimate

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

namespace Experiment
variable (E : M.Experiment)

def FourSteps (u τ : ℝ) : Prop :=
  ∃ δ : ℝ, Fintype.card E.D = 4 ∧ E.a = δ^2 ∧ E.driver.c = (4+δ^4)⁻¹ ∧
    E.n * δ^4 ≤ 2 ∧ u ≤ E.U.card * δ^2 ∧ τ ≤ ((E.n+1-E.k : ℕ):ℝ) * δ^2

def Interior (d r p : ℝ) (t : ℕ) : Prop :=
  ∃ L : E.Confined d r t, 4 * E.n * L.h^2 ≤ p * L.R^2

variable {E} {r d p u τ : ℝ} {t : ℕ}

theorem FourSteps.lower (h : E.FourSteps u τ) (hu : 0 ≤ u) (hτ : 0 ≤ τ) :
    u*τ/4 ≤ E.weight := by
  obtain ⟨_,hd,hδ,hP,hn,hU,hT⟩ := h
  exact E.weight_lower hu hτ hd hδ hP hn hU hT

theorem Interior.loss (h : E.Interior d r p t) : E.cost ≤ p/2 := by
  obtain ⟨L,hl⟩ := h
  have hr := L.radius
  refine L.cost.trans ?_
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hl]

end Experiment

variable {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω]
    (d : ℕ → T) (hd : DenseRange d) (f g : Ω → T → ℂ) (P : ProbabilityMeasure Ω)
    {Ms : ℕ → Model J ℂ} (E : ∀ i, (Ms i).Experiment)
    {K : Set (Set ℂ)} {r a p u τ : ℝ}

include hd in
theorem walk_lower
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (ha : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, a + 2*r ≤ dist x y)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hfm : ∀ t, Measurable (fun ω => f ω t)) (hgm : ∀ t, Measurable (fun ω => g ω t))
    (hp : p < (P : Measure Ω).real (both f g K)) (hp0 : 0 ≤ p)
    (hq : ∀ t, Tendsto (fun i => (E i).sampleLaw t) atTop (𝓝 (P.map (recordings d f g t))))
    (hu : 0 ≤ u) (hτ : 0 ≤ τ)
    (hw : ∀ᶠ i in atTop, (E i).FourSteps u τ)
    (hv : ∀ t, ∀ᶠ i in atTop, (E i).Interior a r p t) :
    ∀ᶠ i in atTop, (u*τ/4)^2 * (p/2) ≤ (Ms i).onePair K := by
  refine seed_from_observations d hd f g P E hk hr hf hg
    (recordings_measurable d f g hfm hgm) hp hp0 hq ?_
    (hw.mono fun i hi => hi.lower hu hτ) (by positivity) ((hv 0).mono fun i hi => hi.loss)
  intro t
  filter_upwards [hv t] with i hi
  obtain ⟨L,_⟩ := hi
  exact L.valid ha

end Model
end PeresOne.Network
end
end PartSeedEstimate
end ArchiveConfinement

section ArchiveFourierWalk
section PartStepCF

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

abbrev Compass := Bool × Bool

def delta (h : ℝ) (a : Compass) : ℂ :=
  if a.1 then (if a.2 then (h:ℂ) else -h)
  else (if a.2 then h * Complex.I else -(h * Complex.I))

theorem delta_sum (h : ℝ) : ∑ a, delta h a = 0 := by
  simp [Fintype.sum_prod_type,delta]

theorem delta_norm (h : ℝ) (a : Compass) : ‖delta h a‖ = |h| := by
  rcases a with ⟨_|_,_|_⟩ <;> simp [delta]

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_sum {α : Type*} (S : Finset α) (x : α → ℝ) :
    phase (∑ i ∈ S, x i) = ∏ i ∈ S, phase (x i) := by
  simp only [phase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

def symbol (h : ℝ) (z : ℂ) := (Real.cos (h*z.re) + Real.cos (h*z.im))/2

theorem phase_pair (x : ℝ) : phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.sin_neg,
    Complex.cos_neg,Complex.ofReal_cos]
  ring

theorem step_symbol (h : ℝ) (z : ℂ) :
    (∑ a, phase (inner ℝ (delta h a) z)) / Fintype.card Compass = symbol h z := by
  have hc : Fintype.card Compass = 4 := by decide
  rw [hc,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,delta,ite_true,Bool.false_eq_true,ite_false,inner_neg_left]
  rw [phase_pair,phase_pair]
  simp [Complex.inner,symbol,mul_comm]
  ring

theorem symbol_abs (h : ℝ) (z : ℂ) : |symbol h z| ≤ 1 := by
  rw [symbol,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by
    linarith [Real.abs_cos_le_one (h*z.re),Real.abs_cos_le_one (h*z.im)])

def kernel (h : ℝ) (z : ℂ) := Real.exp (-(h^2 * ‖z‖^2 / 4))

theorem kernel_abs (h : ℝ) (z : ℂ) : |kernel h z| ≤ 1 := by
  rw [kernel,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem step_error {h R : ℝ} {z : ℂ} (hh : 0 ≤ h) (hz : ‖z‖ ≤ R) (hs : h * R ≤ 1) :
    |symbol h z - kernel h z| ≤ (h * R)^4 := by
  have hR := (norm_nonneg _).trans hz
  have hcos (x : ℝ) (hx : |x| ≤ R) :
      |Real.cos (h*x) - (1-(h*x)^2/2)| ≤ (h*R)^4 * (5/96) := by
    have hu : |h*x| ≤ h*R := by
      rw [abs_mul,abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left hx hh
    exact (Real.cos_bound (hu.trans hs)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hu 4) (by norm_num))
  have hx := abs_le.mp (hcos z.re ((Complex.abs_re_le_norm z).trans hz))
  have hy := abs_le.mp (hcos z.im ((Complex.abs_im_le_norm z).trans hz))
  have hl : h^2 * ‖z‖^2 ≤ (h * R)^2 := by
    rw [mul_pow]
    gcongr
  have hp : 0 ≤ h^2 * ‖z‖^2 := by positivity
  have ht : |-(h^2 * ‖z‖^2 / 4)| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (by positivity)]
    have hb := pow_le_pow_left₀ (by positivity) hs 2
    linarith
  have he := abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)
  have hsq := pow_le_pow_left₀ hp hl 2
  have hid : h^2 * ‖z‖^2 = (h*z.re)^2 + (h*z.im)^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hn : 0 ≤ (h * R)^4 := by positivity
  unfold symbol kernel
  apply abs_le.mpr
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,he.1,he.2,hsq,hid,hn]

end PeresOne.Walk
end
end PartStepCF

section PartFourier

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

def avg {Ω : Type*} (S : Finset Ω) (f : Ω → ℂ) := (∑ x ∈ S, f x) / S.card

theorem avg_product {A B : Type*} (S : Finset A) (T : Finset B) (f : A → ℂ) (g : B → ℂ) :
    avg (S ×ˢ T) (fun x => f x.1 * g x.2) = avg S f * avg T g := by
  simp only [avg,sum_product,←mul_sum,←sum_mul,card_product,Nat.cast_mul,div_mul_div_comm]

theorem avg_independent {D : Type*} [Fintype D] {n : ℕ} (f : Fin n → D → ℂ) :
    avg univ (fun w : Fin n → D => ∏ i, f i (w i)) =
      ∏ i, (∑ a, f i a) / Fintype.card D := by
  rw [avg,prod_div_distrib]
  simp only [Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow]

variable {m n : ℕ} (k : Fin m → ℕ) (w : Fin m → ℂ)

def dot (x w : Fin m → ℂ) := ∑ j, inner ℝ (x j) (w j)
def freq (i : ℕ) := ∑ j, if i < k j then w j else 0

def normBound (w : Fin m → ℂ) := ∑ j, ‖w j‖

theorem freq_bound (i : ℕ) : ‖freq k w i‖ ≤ normBound w := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hj : i < k j <;> simp [hj]

def see {D : Type*} (ξ : D → ℂ) (x : ℂ) (u : Fin n → D) :=
  fun j => x + position ξ u (k j)

theorem dot_see {D : Type*} (ξ : D → ℂ) (x : ℂ) (u : Fin n → D) :
    dot (see k ξ x u) w = inner ℝ x (∑ j, w j) +
      ∑ i, inner ℝ (ξ (u i)) (freq k w i.val) := by
  simp only [dot,see,inner_add_left,sum_add_distrib,inner_sum,position,sum_inner,freq]
  rw [sum_comm (s := univ) (t := univ) (f := fun (j : Fin m) (i : Fin n) =>
    inner ℝ (if i.val < k j then ξ (u i) else 0) (w j))]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i.val < k j <;> simp [h]

def transform (n : ℕ) (h : ℝ) := ∏ i : Fin n, symbol h (freq k w i.val)

theorem trial_cf {V : Type*} (U : Finset V) (site : V → ℂ) (h : ℝ) (n : ℕ) :
    avg (U ×ˢ univ) (fun a : V × (Fin n → Compass) =>
      phase (dot (see k (delta h) (site a.1) a.2) w)) =
      avg U (fun x => phase (inner ℝ (site x) (∑ j, w j))) * (transform k w n h : ℂ) := by
  simp_rw [dot_see,phase_add,phase_sum]
  let f (i : Fin n) (a : Compass) := phase (inner ℝ (delta h a) (freq k w i.val))
  rw [avg_product U univ (fun x => phase (inner ℝ (site x) (∑ j, w j)))
    (fun u : Fin n → Compass => ∏ i, f i (u i)),avg_independent f,transform,Complex.ofReal_prod]
  unfold f
  simp_rw [step_symbol]

theorem product_estimate {α : Type*} (f g : α → ℝ) (L : ℝ) (S : Finset α)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (hd : ∀ i, |f i - g i| ≤ L) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card * L := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have he : |∏ i ∈ S, g i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hg i)
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_succ,add_mul,one_mul,show f a * ∏ i ∈ S, f i - g a * ∏ i ∈ S, g i =
        f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) + (f a - g a) * ∏ i ∈ S, g i by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf a)).trans ih
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (hd a)

end PeresOne.Walk
end
end PartFourier

section PartOverlapTime

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

variable {m n : ℕ} (k : Fin m → ℕ) (w : Fin m → ℂ)

def variance (t : Fin m → ℝ) (w : Fin m → ℂ) :=
  ∑ i, ∑ j, min (t i) (t j) * inner ℝ (w i) (w j)

def seconds (k : Fin m → ℕ) (h : ℝ) (j : Fin m) := h^2 / 2 * k j

theorem shared {a b : ℕ} (ha : a ≤ n) (x y : ℂ) :
    ∑ l : Fin n, inner ℝ (if l.val < a then x else 0) (if l.val < b then y else 0) =
      (min a b : ℕ) * inner ℝ x y := by
  have he (l : ℕ) :
      inner ℝ (if l < a then x else 0) (if l < b then y else 0) =
        if l < min a b then inner ℝ x y else 0 := by
    by_cases h₁ : l < a <;> by_cases h₂ : l < b <;> simp [lt_min_iff,h₁,h₂]
  simp_rw [he]
  have hf : (range n).filter (fun l => l < min a b) = range (min a b) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < min a b then inner ℝ x y else 0),
    ←sum_filter,hf,sum_const,card_range,nsmul_eq_mul]

theorem freq_sq (hk : ∀ j, k j ≤ n) :
    ∑ l : Fin n, ‖freq k w l.val‖^2 =
      ∑ i, ∑ j, (min (k i) (k j) : ℕ) * inner ℝ (w i) (w j) := by
  simp only [←real_inner_self_eq_norm_sq,freq,sum_inner]
  simp only [inner_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => shared (n := n) (a := k i) (b := k j) (hk i) (w i) (w j)

theorem variance_eq (h : ℝ) (hk : ∀ j, k j ≤ n) :
    variance (seconds k h) w = h^2/2 * ∑ l : Fin n, ‖freq k w l.val‖^2 := by
  rw [freq_sq k w hk,variance,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold seconds
  rw [Nat.cast_min,←mul_assoc,mul_min_of_nonneg _ _ (by positivity)]

theorem transform_error {h : ℝ} (hh : 0 ≤ h) (hk : ∀ j, k j ≤ n)
    (hsmall : h * normBound w ≤ 1) :
    |transform k w n h - Real.exp (-(variance (seconds k h) w)/2)| ≤
      n * (h * normBound w)^4 := by
  have he : -(variance (seconds k h) w)/2 =
      ∑ l : Fin n, -(h^2 * ‖freq k w l.val‖^2 / 4) := by
    rw [variance_eq k w h hk,sum_neg_distrib,←sum_div,←mul_sum]
    ring
  rw [he,Real.exp_sum,transform]
  simpa only [card_fin,kernel] using product_estimate
    (fun i : Fin n => symbol h (freq k w i.val)) (fun i => kernel h (freq k w i.val))
    ((h * normBound w)^4) univ
    (fun _ => symbol_abs _ _) (fun _ => kernel_abs _ _)
    (fun i => step_error hh (freq_bound k w i.val) hsmall)

end PeresOne.Walk
end
end PartOverlapTime

section PartWalkCLT

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

variable {m : ℕ} {n : ℕ → ℕ} {h : ℕ → ℝ} {k : ℕ → Fin m → ℕ}
    {t : Fin m → ℝ}

theorem variance_limit {ts : ℕ → Fin m → ℝ}
    (ht : ∀ j, Tendsto (fun i => ts i j) atTop (𝓝 (t j))) (w : Fin m → ℂ) :
    Tendsto (fun i => variance (ts i) w) atTop (𝓝 (variance t w)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((ht i).min (ht j)).mul_const _

theorem transform_limit (hh : Tendsto h atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, 0 ≤ h i)
    (he : Tendsto (fun i => n i * (h i)^4) atTop (𝓝 0))
    (hk : ∀ᶠ i in atTop, ∀ j, k i j ≤ n i)
    (ht : ∀ j, Tendsto (fun i => seconds (k i) (h i) j) atTop (𝓝 (t j)))
    (w : Fin m → ℂ) :
    Tendsto (fun i => transform (k i) w (n i) (h i)) atTop
      (𝓝 (Real.exp (-variance t w/2))) := by
  have hv := variance_limit (ts := fun i => seconds (k i) (h i)) ht w
  have hc := (hv.neg.div_const 2).rexp
  have hsm : ∀ᶠ i in atTop, h i * normBound w ≤ 1 :=
    (hh.mul_const _).eventually_le_const (by simp)
  have hb : Tendsto (fun i => n i * (h i * normBound w)^4) atTop (𝓝 0) := by
    simpa only [mul_pow,←mul_assoc,zero_mul] using he.mul_const ((normBound w)^4)
  have herr : Tendsto (fun i => transform (k i) w (n i) (h i) -
      Real.exp (-variance (seconds (k i) (h i)) w /2)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hb
    filter_upwards [hs,hk,hsm] with i hi hi' hi''
    exact transform_error (k i) w hi hi' hi''
  simpa only [sub_add_cancel,zero_add] using herr.add hc

def ticks (s δ : ℝ) : ℕ := ⌊s / (δ^2/2)⌋₊

theorem ticks_bound {s δ : ℝ} (hs : 0 ≤ s) (hd : 0 < δ) :
    s - δ^2/2 ≤ δ^2/2 * ticks s δ ∧ δ^2/2 * ticks s δ ≤ s := by
  have hp : 0 < δ^2/2 := by positivity
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (s/(δ^2/2)))
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hs hp.le))
  unfold ticks
  constructor <;> linarith only [hu,hl]

theorem ticks_limit {s : ℝ} (hs : 0 ≤ s) (hh : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < h i) :
    Tendsto (fun i => h i^2 / 2 * ticks s (h i)) atTop (𝓝 s) := by
  have hy : Tendsto (fun i => s - h i^2/2) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub ((hh.pow 2).div_const 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hy tendsto_const_nhds
    (hp.mono fun i hi => (ticks_bound hs hi).1) (hp.mono fun i hi => (ticks_bound hs hi).2)

theorem fourth_limit {b : ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, n i * h i^2 ≤ b) :
    Tendsto (fun i => n i * h i^4) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => b * h i^2) atTop (𝓝 0) := by simpa using (hh.pow 2).const_mul b
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ ht
  filter_upwards [hn] with i hi
  convert mul_le_mul_of_nonneg_right hi (sq_nonneg (h i)) using 1
  ring

end PeresOne.Walk
end
end PartWalkCLT
end ArchiveFourierWalk

section ArchiveJointLaw
section PartWrapCF

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

open Observation
open scoped ENNReal

theorem integral_push {Ω X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset Ω) (hS : S.Nonempty) (f : Ω → X) (g : X → ℂ) :
    (∫ x, g x ∂(uniformPush S hS f : Measure X)) = avg S (fun w => g (f w)) := by
  change (∫ x, g x ∂((S.card : ℝ≥0∞)⁻¹ • (∑ w ∈ S, Measure.dirac (f w)))) = _
  rw [integral_smul_measure,integral_finsetSum_measure
    (fun _ _ => integrable_dirac (by simp)),ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,avg,div_eq_inv_mul]
  simp_rw [integral_dirac]

variable {m : ℕ}

abbrev Space (m : ℕ) := PiLp 2 (fun _ : Fin m ⊕ Fin m => ℂ)

def pack (z : Duo m) : Space m := WithLp.toLp 2 (Sum.elim z.1 z.2)
def unpack (w : Space m) : Duo m :=
  (fun j => w.ofLp (Sum.inl j),fun j => w.ofLp (Sum.inr j))

theorem pack_continuous : Continuous (pack : Duo m → Space m) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m ⊕ Fin m => ℂ)).comp
  apply continuous_pi
  intro i
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem unpack_continuous : Continuous (unpack : Space m → Duo m) :=
  Continuous.prodMk
    (continuous_pi fun j => (continuous_apply (Sum.inl j)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin m ⊕ Fin m => ℂ)))
    (continuous_pi fun j => (continuous_apply (Sum.inr j)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin m ⊕ Fin m => ℂ)))

theorem pack_inner (z : Duo m) (w : Space m) :
    inner ℝ (pack z) w = dot z.1 (unpack w).1 + dot z.2 (unpack w).2 := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  rfl

theorem unpack_measure (μ : ProbabilityMeasure (Duo m)) :
    (μ.map pack).map unpack = μ := by
  apply Subtype.ext
  change ((μ.map pack).map unpack : Measure (Duo m)) = (μ : Measure (Duo m))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map unpack_continuous.measurable pack_continuous.measurable,
    show (unpack (m := m)) ∘ pack = id from rfl,Measure.map_id]

def cf (μ : ProbabilityMeasure (Duo m)) (w : Duo m) :=
  ∫ x, phase (dot x.1 w.1 + dot x.2 w.2) ∂(μ : Measure (Duo m))

theorem cf_eq (μ : ProbabilityMeasure (Duo m)) (w : Space m) :
    charFun (μ.map pack : Measure (Space m)) w = cf μ (unpack w) := by
  rw [ProbabilityMeasure.toMeasure_map,charFun_apply,
    integral_map_of_stronglyMeasurable pack_continuous.measurable
      (by apply Continuous.stronglyMeasurable; fun_prop)]
  simp_rw [pack_inner]
  rfl

theorem law_limit {μ : ProbabilityMeasure (Duo m)} {μs : ℕ → ProbabilityMeasure (Duo m)}
    (h : ∀ w, Tendsto (fun n => cf (μs n) w) atTop (𝓝 (cf μ w))) :
    Tendsto μs atTop (𝓝 μ) := by
  have ht : Tendsto (fun n => (μs n).map pack) atTop (𝓝 (μ.map pack)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simp_rw [cf_eq]
    exact h _
  have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht unpack_continuous
  simpa only [unpack_measure] using h'

end PeresOne.Walk
end
end PartWrapCF

section PartJointCLT

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

open Observation Network.Driver

variable {m : ℕ}

def startCF {V : Type*} (U : Finset V) (site : V → ℂ) (z : ℂ) :=
  avg U fun x => phase (inner ℝ (site x) z)

def bmCF (φ : ℂ → ℂ) (t : Fin m → ℝ) (w : Fin m → ℂ) :=
  φ (∑ j, w j) * (Real.exp (-variance t w/2) : ℂ)

def PairLaw (φ : ℂ → ℂ) (t : Fin m → ℝ) (μ : ProbabilityMeasure (Duo m)) : Prop :=
  ∀ w : Duo m, cf μ w = bmCF φ t w.1 * bmCF φ t w.2

structure Plan where
  V : Type
  U : Finset V
  site : V → ℂ
  n : ℕ
  h : ℝ
  nonempty : (choices U Compass n).Nonempty

namespace Plan
variable (L : Plan) (k : Fin m → ℕ)

def start := startCF L.U L.site

def read (w : Input L.V Compass L.n) :=
  see k (delta L.h) (L.site w.1) w.2

def samples : ProbabilityMeasure (Duo m) :=
  uniformPush ((choices L.U Compass L.n) ×ˢ (choices L.U Compass L.n))
    (L.nonempty.product L.nonempty) (fun w => (L.read k w.1,L.read k w.2))

def single (w : Fin m → ℂ) :=
  L.start (∑ j, w j) * (transform k w L.n L.h : ℂ)

theorem samples_cf (w : Duo m) : cf (L.samples k) w = L.single k w.1 * L.single k w.2 := by
  rw [cf,samples,integral_push]
  simp_rw [phase_add]
  let f (v : Fin m → ℂ) (x : Input L.V Compass L.n) := phase (dot (L.read k x) v)
  rw [avg_product _ _ (f w.1) (f w.2)]
  exact congrArg₂ (· * ·) (trial_cf k w.1 L.U L.site L.h L.n)
    (trial_cf k w.2 L.U L.site L.h L.n)

variable {Ls : ℕ → Plan} {ks : ℕ → Fin m → ℕ} {φ : ℂ → ℂ} {t : Fin m → ℝ}
    {μ : ProbabilityMeasure (Duo m)}

theorem fdd (hb : PairLaw φ t μ)
    (hφ : ∀ z, Tendsto (fun i => (Ls i).start z) atTop (𝓝 (φ z)))
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, 0 ≤ (Ls i).h)
    (he : Tendsto (fun i => (Ls i).n * (Ls i).h^4) atTop (𝓝 0))
    (hk : ∀ᶠ i in atTop, ∀ j, ks i j ≤ (Ls i).n)
    (ht : ∀ j, Tendsto (fun i => seconds (ks i) (Ls i).h j) atTop (𝓝 (t j))) :
    Tendsto (fun i => (Ls i).samples (ks i)) atTop (𝓝 μ) := by
  have ha (w : Fin m → ℂ) :
      Tendsto (fun i => (Ls i).single (ks i) w) atTop (𝓝 (bmCF φ t w)) :=
    (hφ _).mul (transform_limit hh hs he hk ht w).ofReal
  apply law_limit
  intro w
  simp_rw [samples_cf,hb w]
  exact (ha _).mul (ha _)

theorem fdd_ticks {b : ℝ} (hb : PairLaw φ t μ)
    (hφ : ∀ z, Tendsto (fun i => (Ls i).start z) atTop (𝓝 (φ z)))
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, 0 < (Ls i).h)
    (hn : ∀ᶠ i in atTop, (Ls i).n * (Ls i).h^2 ≤ b)
    (hk : ∀ᶠ i in atTop, ∀ j, ticks (t j) (Ls i).h ≤ (Ls i).n)
    (ht : ∀ j, 0 ≤ t j) :
    Tendsto (fun i => (Ls i).samples (fun j => ticks (t j) (Ls i).h)) atTop (𝓝 μ) :=
  fdd hb hφ hh (hs.mono fun _ hi => hi.le) (fourth_limit hh hn) hk
    (fun j => ticks_limit (ht j) hh hs)

end Plan

end PeresOne.Walk
end
end PartJointCLT
end ArchiveJointLaw

section ArchiveQuadrature
section PartQuadOne

noncomputable section
open Finset MeasureTheory Filter Topology
namespace PeresOne.Quadrature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s h ε : ℝ} {n : ℕ}

def atGrid (h : ℝ) (i : ℕ) := h * i

theorem cell_length (h : ℝ) (i : ℕ) : atGrid h (i+1) - atGrid h i = h := by
  simp [atGrid,mul_add]

theorem cell_bound (hh : 0 ≤ h) (hn : h * n = s) {i : ℕ} (hi : i < n)
    {x : ℝ} (hx : x ∈ Set.uIoc (atGrid h i) (atGrid h (i+1))) :
    x ∈ Set.Icc 0 s ∧ atGrid h i ∈ Set.Icc 0 s ∧ dist (atGrid h i) x ≤ h := by
  have h0 : 0 ≤ atGrid h i := by unfold atGrid; positivity
  have hle : atGrid h (i+1) ≤ s :=
    hn ▸ (show atGrid h (i+1) ≤ h * n from
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hh)
  have hd := cell_length h i
  rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hx
  rw [Real.dist_eq,abs_le]
  exact ⟨⟨h0.trans hx.1.le,hx.2.trans hle⟩,⟨h0,hx.1.le.trans (hx.2.trans hle)⟩,
    by constructor <;> linarith⟩

theorem line_error (hh : 0 ≤ h) (hn : h * n = s) (a : ℕ → E)
    {f : ℝ → E} (hf : Continuous f)
    (he : ∀ i < n, ∀ y ∈ Set.uIoc (atGrid h i) (atGrid h (i+1)), ‖a i - f y‖ ≤ ε) :
    ‖h • (∑ i ∈ range n, a i) - ∫ x in (0:ℝ)..s, f x‖ ≤ ε * s := by
  have hi : ∑ i ∈ range n, (∫ x in atGrid h i..atGrid h (i+1), f x) =
      ∫ x in (0:ℝ)..s, f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ => hf.intervalIntegrable _ _)]
    simp [atGrid,hn]
  rw [←hi,smul_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _i ∈ range n, ε*h) ?_ ?_)
  · refine sum_le_sum fun i hi' => ?_
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => a i - f y) (he i (mem_range.mp hi'))
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const,cell_length,abs_of_nonneg hh] at ht
    exact ht
  · rw [sum_const,card_range,nsmul_eq_mul,←hn]
    exact le_of_eq (by ring)

def plane (s : ℝ) (f : ℝ × ℝ → E) := ∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s, f (x,y)

omit [CompleteSpace E] in
theorem integral_continuous (hs : 0 < s) {f : ℝ × ℝ → E} (hf : Continuous f) :
    Continuous (fun x => ∫ y in (0:ℝ)..s, f (x,y)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hu := (isCompact_Icc (a := x-1) (b := x+1)).prod (isCompact_Icc (a := 0) (b := s))
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hu.uniformContinuousOn_of_continuous hf.continuousOn) (ε/2/s) (by positivity)
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro a ha
  obtain ⟨had,ha1⟩ := lt_min_iff.mp ha
  rw [Real.dist_eq,abs_lt] at ha1
  have hfg (z : ℝ) : Continuous (fun y => f (z,y)) := hf.comp (by fun_prop : Continuous fun y => (z,y))
  rw [dist_eq_norm_sub,←intervalIntegral.integral_sub
    ((hfg a).intervalIntegrable _ _) ((hfg x).intervalIntegrable _ _)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2/s) ?_) ?_
  · intro y hy
    rw [Set.uIoc_of_le hs.le,Set.mem_Ioc] at hy
    have hy' : y ∈ Set.Icc 0 s := ⟨hy.1.le,hy.2⟩
    rw [←dist_eq_norm_sub]
    exact (he (a,y) ⟨⟨by linarith,by linarith⟩,hy'⟩
      (x,y) ⟨⟨by linarith,by linarith⟩,hy'⟩ (by simpa [Prod.dist_eq] using had)).le
  · rw [sub_zero,abs_of_pos hs,div_mul_cancel₀ _ hs.ne']
    exact half_lt_self hε

end PeresOne.Quadrature
end
end PartQuadOne

section PartQuadPlane

noncomputable section
open Finset MeasureTheory Filter Topology
namespace PeresOne.Quadrature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s h ε : ℝ} {n : ℕ}

def grid (n : ℕ) (h : ℝ) (f : ℝ × ℝ → E) :=
  ∑ i ∈ range n, ∑ j ∈ range n, f (atGrid h i,atGrid h j)

theorem plane_error (hh : 0 ≤ h) (hs : 0 < s) (hn : h * n = s)
    {f : ℝ × ℝ → E} (hf : Continuous f)
    (he : ∀ x ∈ Set.Icc 0 s ×ˢ Set.Icc 0 s, ∀ y ∈ Set.Icc 0 s ×ˢ Set.Icc 0 s,
      dist x y ≤ h → dist (f x) (f y) ≤ ε) :
    ‖h^2 • grid n h f - plane s f‖ ≤ ε * (s^2) := by
  rw [grid,plane,sq,sq,←smul_smul,←mul_assoc]
  let a (i : ℕ) := h • ∑ j ∈ range n, f (atGrid h i,atGrid h j)
  have heq : h • (∑ i ∈ range n, ∑ j ∈ range n, f (atGrid h i,atGrid h j)) =
      ∑ i ∈ range n, a i := by rw [smul_sum]
  rw [heq]
  refine line_error hh hn a (integral_continuous hs hf) ?_
  intro i hi x hx
  refine line_error hh hn (fun j => f (atGrid h i,atGrid h j))
    (show Continuous (fun y => f (x,y)) from hf.comp (by fun_prop : Continuous fun y => (x,y))) ?_
  intro j hj y hy
  obtain ⟨hx₁,hx₂,hx₃⟩ := cell_bound hh hn hi hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := cell_bound hh hn hj hy
  rw [←dist_eq_norm_sub]
  exact he _ ⟨hx₂,hy₂⟩ _ ⟨hx₁,hy₁⟩ (by rw [Prod.dist_eq]; exact max_le hx₃ hy₃)

theorem plane_limit {N : ℕ → ℕ} {δ : ℕ → ℝ} (hs : 0 < s)
    (hh : Tendsto δ atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, 0 ≤ δ i ∧ δ i * N i = s)
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    Tendsto (fun i => (δ i)^2 • grid (N i) (δ i) f) atTop (𝓝 (plane s f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu := (isCompact_Icc (a := 0) (b := s)).prod (isCompact_Icc (a := 0) (b := s))
  obtain ⟨r,hr,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hu.uniformContinuousOn_of_continuous hf.continuousOn) (ε/2/s^2) (by positivity)
  filter_upwards [hh.eventually_lt_const hr,hn] with i hi hn'
  rw [dist_eq_norm_sub]
  have he : ε/2/s^2 * s^2 < ε := by rw [div_mul_cancel₀ _ (by positivity)]; exact half_lt_self hε
  exact lt_of_le_of_lt (plane_error hn'.1 hs hn'.2 hf
    (fun x hx y hy hd => (hcont x hx y hy (hd.trans_lt hi)).le)) he

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem grid_fin (n : ℕ) (h : ℝ) (f : ℝ × ℝ → E) :
    grid n h f =
    ∑ p : Fin n × Fin n, f (atGrid h p.1.val,atGrid h p.2.val) := by
  rw [Fintype.sum_prod_type]
  rw [grid,←Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, f (atGrid h i,atGrid h j))]
  exact sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range
    (fun j => f (atGrid h i.val,atGrid h j)) n).symm

end PeresOne.Quadrature
end
end PartQuadPlane

section PartStartSquare

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

open Quadrature Observation
def point (o : ℂ) (p : ℝ × ℝ) := o + p.1 + p.2 * Complex.I

def phaseAt (o z : ℂ) (p : ℝ × ℝ) := phase (inner ℝ (point o p) z)
def squareCF (o : ℂ) (s : ℝ) (z : ℂ) := plane s (phaseAt o z) / (s:ℂ)^2

theorem phaseAt_continuous (o z : ℂ) : Continuous (phaseAt o z) := by
  unfold phaseAt phase point
  fun_prop

namespace Plan
variable (L : Plan)

structure Square (o : ℂ) (s : ℝ) where
  size : ℕ
  side : L.h * size = s
  label : Fin size × Fin size → L.V
  injective : Function.Injective label
  support : L.U = univ.map ⟨label,injective⟩
  embedding : ∀ i, L.site (label i) =
    point o (atGrid L.h i.1.val,atGrid L.h i.2.val)

variable {L} {s : ℝ} {o : ℂ}

theorem Square.area (S : L.Square o s) : (L.U.card : ℝ) * L.h^2 = s^2 := by
  rw [S.support,card_map,card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul]
  exact Eq.trans (by ring : _ = (L.h * S.size)^2) (congrArg (fun z : ℝ => z^2) S.side)

theorem Square.start_eq (S : L.Square o s) (hs : 0 < s) (z : ℂ) :
    L.start z = L.h^2 • grid S.size L.h (phaseAt o z) / (s:ℂ)^2 := by
  have he : (L.U.card : ℂ) * (L.h:ℂ)^2 = (s:ℂ)^2 := by exact_mod_cast S.area
  have hp : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [start,startCF,avg,grid_fin,Complex.real_smul,Complex.ofReal_pow]
  have hsum : ∑ x ∈ L.U, phase (inner ℝ (L.site x) z) =
      ∑ p : Fin S.size × Fin S.size, phaseAt o z (atGrid L.h p.1.val,atGrid L.h p.2.val) := by
    rw [S.support,sum_map]
    simp [phaseAt,S.embedding]
  rw [hsum]
  apply (eq_div_iff (pow_ne_zero _ hp)).mpr
  rw [←he,←mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (card_pos.mpr
    (nonempty_product.mp L.nonempty).1).ne')]
  ring

variable {Ls : ℕ → Plan}

theorem square_start_limit (hs : 0 < s) (S : ∀ i, (Ls i).Square o s)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < (Ls i).h) (z : ℂ) :
    Tendsto (fun i => (Ls i).start z) atTop (𝓝 (squareCF o s z)) := by
  simp_rw [fun i => (S i).start_eq hs z]
  exact (plane_limit (N := fun i => (S i).size) hs hh
    (hp.mono fun i hi => ⟨hi.le,(S i).side⟩) (phaseAt_continuous o z)).div_const _

theorem square_fdd {m : ℕ} {b : ℝ} {μ : ProbabilityMeasure (Duo m)} {t : Fin m → ℝ}
    (hs : 0 < s) (S : ∀ i, (Ls i).Square o s)
    (hb : PairLaw (squareCF o s) t μ)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, 0 < (Ls i).h)
    (hn : ∀ᶠ i in atTop, (Ls i).n * (Ls i).h^2 ≤ b)
    (hk : ∀ᶠ i in atTop, ∀ j, ticks (t j) (Ls i).h ≤ (Ls i).n)
    (ht : ∀ j, 0 ≤ t j) :
    Tendsto (fun i => (Ls i).samples (fun j => ticks (t j) (Ls i).h)) atTop (𝓝 μ) :=
  fdd_ticks hb (square_start_limit hs S hh hp) hh hp hn hk ht

end Plan

end PeresOne.Walk
end
end PartStartSquare
end ArchiveQuadrature

section ArchiveCriteria
section PartGreenTest

noncomputable section
open Finset Filter Topology
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) {θ : ℝ}

def operator (u : V → ℝ) (x : V) := u x - G.step univ u x

theorem operator_mean (h : G.Safe θ) {k : V → ℝ} (hk : ∀ j, 0 ≤ k j) :
    G.operator (G.mean k univ) = k := by
  ext x
  rw [operator,sub_eq_iff_eq_add]
  simpa [src] using G.mean_solves k h hk univ x

theorem operator_symmetric (u v : V → ℝ) :
    pair u (G.operator v) = pair v (G.operator u) := by
  have he (a b : V → ℝ) : pair a (G.operator b) = pair a b - pair a (G.step univ b) := by
    simp only [pair,operator,mul_sub,sum_sub_distrib]
  rw [he,he,pair_swap u v,G.pair_step,G.pair_step]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

theorem green_test (h : G.Safe θ) {k : V → ℝ} (hk : ∀ j, 0 ≤ k j) (u : V → ℝ) :
    pair (G.mean k univ) (G.operator u) = pair u k := by
  rw [operator_symmetric,G.operator_mean h hk]

theorem reciprocity (h : G.Safe θ) {k l : V → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hl : ∀ i, 0 ≤ l i) :
    pair (G.mean k univ) l = pair (G.mean l univ) k := by
  simpa only [G.operator_mean h hl] using G.green_test h hk (G.mean l univ)

theorem residual_identity (h : G.Safe θ) {k l : V → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hl : ∀ i, 0 ≤ l i) (u : V → ℝ) :
    pair (G.mean k univ) l - pair u l = pair (G.mean l univ) (k - G.operator u) := by
  rw [G.reciprocity h hk hl,←G.green_test h hl u]
  simp only [pair,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem residual_bound (h : G.Safe θ) {k l b : V → ℝ} {ε H : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hl : ∀ i, 0 ≤ l i) (hb : ∀ i, 0 ≤ b i)
    (hB : G.Barrier b H) (hH : 0 ≤ H) (hm : ∑ i, l i ≤ 2)
    (hε : 0 ≤ ε) {u : V → ℝ} (hu : ∀ i, |k i - G.operator u i| ≤ ε * b i) :
    |pair (G.mean k univ) l - pair u l| ≤ ε * (2*H) := by
  rw [G.residual_identity h hk hl]
  refine le_trans (b := ε * pair (G.mean l univ) b) ?_ ?_
  · unfold pair
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hi := G.mean_nonneg h hl univ i
    rw [abs_mul,abs_of_nonneg hi,Pi.sub_apply,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hu i) hi
  · rw [G.reciprocity h hl hb]
    apply mul_le_mul_of_nonneg_left _ hε
    have ht := G.shift_bound b h hb hB hH hl hm 1
    simpa using ht

end PeresOne.Network
end
end PartGreenTest

section PartConsistency

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network

namespace Model
variable {J X : Type*} [Fintype J] {M : Model J X} {q : J → X → Prop}
    {N : ℕ} {B C H : ℝ}

def Accurate (M : Model J X) (i : J) (u : M.V → ℝ) (ε : ℝ) : Prop :=
  ∀ v, |M.W.k i v - M.G.operator (M.scale^2 • u) v| ≤ ε * M.b v

theorem Setup.approximation (s : M.Setup q N B C H) {i : J} {u : M.V → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hu : M.Accurate i u ε) (j : J) :
    |M.matrix i j - pair u (M.W.k j)| ≤ ε * (2*H) := by
  have he := M.G.residual_bound M.safe (M.W.k_nonneg i) (M.W.k_nonneg j)
    M.source s.barrier s.upper (s.mass j) hε hu
  have hm : 1 ≤ M.scale^2 := one_le_pow₀ s.normalization
  have hp : 0 < M.scale^2 := lt_of_lt_of_le zero_lt_one hm
  rw [pair_swap (M.scale^2 • u),scaled_pair,pair_swap (M.W.k j)] at he
  rw [matrix,covariance,div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hm).trans he

variable (Ms : ℕ → Model J X) (A : J → J → ℝ)

def Consistent : Prop :=
  ∀ i : J, ∃ (u : ∀ n, (Ms n).V → ℝ) (ε : ℕ → ℝ),
    Tendsto ε atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 ≤ ε n ∧ (Ms n).Accurate i (u n) (ε n)) ∧
    ∀ j, Tendsto (fun n => pair (u n) ((Ms n).W.k j)) atTop (𝓝 (A i j))

variable {Ms A}

theorem Consistent.matrix_limit (h : Consistent Ms A)
    (hs : ∀ᶠ n in atTop, (Ms n).Setup q N B C H) (i j : J) :
    Tendsto (fun n => (Ms n).matrix i j) atTop (𝓝 (A i j)) := by
  obtain ⟨u,ε,hε,hu,ha⟩ := h i
  let y (n : ℕ) := pair (u n) ((Ms n).W.k j)
  have ht : Tendsto (fun n => ε n * (2*H)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε.mul_const (2*H)
  have he : Tendsto (fun n => (Ms n).matrix i j - y n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((hs.and hu).mono fun n ⟨s,hp,hv⟩ => s.approximation hp hv j) ht
  simpa only [y,sub_add_cancel,zero_add] using he.add (ha j)

theorem Consistent.gaussian_limit (h : Consistent Ms A)
    (hs : ∀ᶠ n in atTop, (Ms n).Setup q N B C H) {μ : ProbabilityMeasure (Twin J)}
    (ht : GaussianTwin μ (twinQuad A)) :
    Tendsto (fun n => (Ms n).law) atTop (𝓝 μ) :=
  law_convergence ht (h.matrix_limit hs)

end Model
end PeresOne.Network
end
end PartConsistency

section PartMatchedLimit

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

variable {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω]
    (d : ℕ → T) (hd : DenseRange d) (f g : Ω → T → ℂ) (P : ProbabilityMeasure Ω)
    {Ms : ℕ → Model J ℂ} (E : ∀ i, (Ms i).Experiment)
    {K : Set (Set ℂ)} {r a p u τ : ℝ}

include hd in
theorem continuous_to_mesh
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (ha : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, a + 2*r ≤ dist x y)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hfm : ∀ t, Measurable (fun ω => f ω t)) (hgm : ∀ t, Measurable (fun ω => g ω t))
    (hp : p < (P : Measure Ω).real (both f g K)) (hp0 : 0 ≤ p)
    (hq : ∀ t, Tendsto (fun i => (E i).sampleLaw t) atTop (𝓝 (P.map (recordings d f g t))))
    (hu : 0 ≤ u) (hτ : 0 ≤ τ)
    (hw : ∀ᶠ i in atTop, (E i).FourSteps u τ)
    (hv : ∀ t, ∀ᶠ i in atTop, (E i).Interior a r p t)
    {μ : ProbabilityMeasure (Twin J)} {A : J → J → ℝ}
    {q : J → ℂ → Prop} {N : ℕ} {B C H : ℝ}
    (hμ : GaussianTwin μ (twinQuad A)) (hm : Consistent Ms A)
    (hC : 0 ≤ C) (hp1 : factor H ((u*τ/4)^2 * (p/2)) ≤ 1)
    (hs : ∀ᶠ n in atTop, (Ms n).Setup q N B C H) (k : ℕ) :
    (μ : Measure (Twin J)).real (MeshEvent K q (allowance B H k))ᶜ ≤
      (1 - factor H ((u*τ/4)^2 * (p/2)))^k + 4*C*(1/2:ℝ)^N :=
  finite_block hμ (hm.matrix_limit hs) hC hp1 hs
    (walk_lower d hd f g P E hk hr ha hf hg hfm hgm hp hp0 hq hu hτ hw hv).frequently k

end Model
end PeresOne.Network
end
end PartMatchedLimit
end ArchiveCriteria

section ArchiveGridSeed
section PartTrialTime

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Walk

variable {s t h : ℝ}

theorem ticks_mono (hst : s ≤ t) (h : ℝ) : ticks s h ≤ ticks t h :=
  Nat.floor_mono (div_le_div_of_nonneg_right hst (by positivity))

theorem duration (ht : 0 ≤ t) (hh : 0 < h) :
    ticks (t+1) h * h^2 ≤ 2*(t+1) := by
  linarith only [(ticks_bound (show 0 ≤ t+1 by positivity) hh).2]

theorem time_mass (ht : 0 ≤ t) (hh : 0 < h) :
    2 ≤ ((ticks (t+1) h + 1 - ticks t h : ℕ) : ℝ) * h^2 := by
  have he := ticks_mono (show t ≤ t+1 by linarith) h
  rw [Nat.cast_sub (by omega : ticks t h ≤ ticks (t+1) h + 1),Nat.cast_add,Nat.cast_one]
  linarith only [(ticks_bound (show 0 ≤ t+1 by positivity) hh).1,(ticks_bound ht hh).2]

theorem growth {p R : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hr : 8*(t+1) ≤ p*R^2) :
    4 * ticks (t+1) h * h^2 ≤ p*R^2 := by
  linarith only [duration ht hh,hr]

theorem friction {δ : ℕ → ℝ} (ht : 0 ≤ t)
    (hh : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < δ i) :
    ∀ᶠ i in atTop, ticks (t+1) (δ i) * δ i^4 ≤ 2 := by
  have hu := fourth_limit (n := fun i => ticks (t+1) (δ i)) hh
    (hp.mono fun _ hi => duration ht hi)
  exact hu.eventually_le_const (by norm_num)

end PeresOne.Walk
end
end PartTrialTime

section PartGridTrial

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

open Walk

structure GridTrial (M : Model J ℂ) where
  site : M.V → ℂ
  U : Finset M.V
  nonempty : U.Nonempty
  driver : M.G.Driver Compass
  h : ℝ
  positive : 0 < h
  price : ∀ x, h^2 ≤ M.b x
  edge : driver.c = (4+h^4)⁻¹

namespace GridTrial
variable (L : M.GridTrial) {s T R r a p : ℝ} {o : ℂ}

def plan (T : ℝ) : Plan where
  V := M.V
  U := L.U
  site := L.site
  n := ticks (T+1) L.h
  h := L.h
  nonempty := L.nonempty.product univ_nonempty

def experiment (T R : ℝ) (t : ℕ → ℝ) : M.Experiment where
  D := Compass
  driver := L.driver
  a := L.h^2
  price := sq_nonneg _
  affordable := L.price
  U := L.U
  n := ticks (T+1) L.h
  k := ticks T L.h
  exists_word := (L.plan T).nonempty
  record := fun _ w => see (fun j => ticks (t j.val) L.h) (delta L.h) (L.site w.1) w.2
  escape := fun w => hit (delta L.h) R 0 w.2

structure Inside (R r a : ℝ) where
  good : ℂ → Prop
  rule : L.driver.Embeds L.site (delta L.h) good
  starts : ∀ x ∈ L.U, ∀ z, ‖z‖ < R → good (L.site x + z)
  near : ∀ v z, dist z (L.site v) < r → M.near v z
  accept : ∀ S, LongChain L.site L.h a S → S ∈ M.D

variable {L} {t : ℕ → ℝ}

def Inside.confined (F : L.Inside R r a) (hR : 0 < R) (ht : ∀ j, t j ≤ T) (m : ℕ) :
    (L.experiment T R t).Confined a r m where
  site := L.site
  ξ := delta L.h
  good := F.good
  R := R
  h := L.h
  radius := hR
  step := L.positive.le
  centered := delta_sum _
  size := fun d => ((delta_norm L.h d).trans (abs_of_pos L.positive)).le
  rule := F.rule
  starts := F.starts
  cutoff := fun _ _ => Iff.rfl
  time := ticks_mono (show T ≤ T+1 by linarith) _
  record := fun _ _ i => ⟨_,ticks_mono (ht i.val) L.h,rfl⟩
  near := F.near
  accept := F.accept

theorem Inside.interior (F : L.Inside R r a) (hR : 0 < R) (hT : 0 ≤ T)
    (ht : ∀ j, t j ≤ T) (hb : 8*(T+1) ≤ p*R^2) (m : ℕ) :
    (L.experiment T R t).Interior a r p m :=
  ⟨F.confined hR ht m,growth hT L.positive hb⟩

theorem fourSteps (S : (L.plan T).Square o s) (hT : 0 ≤ T)
    (h : ticks (T+1) L.h * L.h^4 ≤ 2) :
    (L.experiment T R t).FourSteps (s^2) 2 :=
  ⟨L.h,by change Fintype.card Compass = 4; decide,rfl,L.edge,h,S.area.ge,time_mass hT L.positive⟩

variable {Ms : ℕ → Model J ℂ} (Ls : ∀ i, (Ms i).GridTrial)

theorem sample_limit {m : ℕ} {μ : ProbabilityMeasure (Duo m)}
    (S : ∀ i, ((Ls i).plan T).Square o s) (hs : 0 < s) (hT : 0 ≤ T)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ T)
    (hb : PairLaw (squareCF o s) (fun j : Fin m => t j.val) μ) :
    Tendsto (fun i => ((Ls i).experiment T R t).sampleLaw m) atTop (𝓝 μ) :=
  Plan.square_fdd (Ls := fun i => (Ls i).plan T) (b := 2*(T+1)) hs S hb hh
    (Eventually.of_forall fun i => (Ls i).positive)
    (Eventually.of_forall fun i => duration hT (Ls i).positive)
    (Eventually.of_forall fun i j => ticks_mono (by linarith [(ht j.val).2]) (Ls i).h)
    (fun j => (ht j.val).1)

end GridTrial

end Model
end PeresOne.Network
end
end PartGridTrial

section PartGridLimit

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

open Walk

abbrev Horizon (T : ℝ) := Set.Icc (0:ℝ) T

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
  (P : ProbabilityMeasure Ω) (f g : Ω → Horizon T → ℂ) (o : ℂ) (s : ℝ)
def BrownianRecords : Prop :=
  ∀ (d : ℕ → Horizon T) (m : ℕ), PairLaw (squareCF o s)
    (fun j : Fin m => (d j.val).val) (P.map (recordings d f g m))

variable {P f g o s}
  {K : Set (Set ℂ)} {R a r p : ℝ}
  {Ms : ℕ → Model J ℂ} (Ls : ∀ i, (Ms i).GridTrial)

def seedMass (s p : ℝ) := (s^2*2/4)^2 * (p/2)

theorem seedMass_pos (hs : 0 < s) (hp : 0 < p) : 0 < seedMass s p := by
  unfold seedMass
  positivity

theorem grid_seed (hs : 0 < s) (hT : 0 ≤ T) (hR : 0 < R) (hb : 8*(T+1) ≤ p*R^2)
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (ha : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, a + 2*r ≤ dist x y)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hfm : ∀ t, Measurable (fun ω => f ω t)) (hgm : ∀ t, Measurable (fun ω => g ω t))
    (hlaw : BrownianRecords P f g o s)
    (hp : p < (P : Measure Ω).real (both f g K)) (hp0 : 0 ≤ p)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hU : ∀ i, ((Ls i).plan T).Square o s)
    (hi : ∀ᶠ i in atTop, Nonempty ((Ls i).Inside R r a)) :
    ∀ᶠ i in atTop, seedMass s p ≤ (Ms i).onePair K := by
  let : Nonempty (Horizon T) := ⟨⟨0,le_refl _,hT⟩⟩
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (Horizon T)
  let t (j : ℕ) := (d j).val
  have ht (j : ℕ) : 0 ≤ t j ∧ t j ≤ T := (d j).property
  refine walk_lower (r := r) (a := a) (p := p) (u := s^2) (τ := 2) d hd f g P
    (fun i => (Ls i).experiment T R t) hk hr ha hf hg hfm hgm hp hp0
    (fun m => GridTrial.sample_limit Ls hU hs hT hh ht (hlaw d m))
    (sq_nonneg _) (by norm_num) ?_ ?_
  · filter_upwards [Walk.friction hT hh (Eventually.of_forall fun i => (Ls i).positive)]
      with i h
    exact GridTrial.fourSteps (hU i) hT h
  · intro m
    filter_upwards [hi] with i vi
    obtain ⟨F⟩ := vi
    exact F.interior hR hT (fun j => (ht j).2) hb m

end Model
end PeresOne.Network
end
end PartGridLimit
end ArchiveGridSeed

section ArchiveBrownianLaw
section PartRealBM

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PeresOne.Brownian
open Walk Observation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {m : ℕ}

def combo (X : ℝ≥0 → Ω → ℝ) (t : Fin m → ℝ≥0) (a : Fin m → ℝ) (ω : Ω) :=
  ∑ j, a j * X (t j) ω

def quadratic (t : Fin m → ℝ≥0) (a : Fin m → ℝ) :=
  ∑ i, ∑ j, min (t i : ℝ) (t j : ℝ) * (a i * a j)

omit [IsProbabilityMeasure P] in
theorem combo_has_law (h : IsPreBrownianReal X P) (t : Fin m → ℝ≥0) (a : Fin m → ℝ) :
    HasGaussianLaw (combo X t a) P := by
  exact ((h.isGaussianProcess.comp_right t).smul a).hasGaussianLaw_fun_sum (I := univ)

omit [IsProbabilityMeasure P] in
theorem combo_mean (h : IsPreBrownianReal X P) (t : Fin m → ℝ≥0) (a : Fin m → ℝ) :
    ∫ ω, combo X t a ω ∂P = 0 := by
  rw [show combo X t a = (fun ω => ∑ j, a j * X (t j) ω) from rfl,
    integral_finsetSum _ fun j _ => (h.integrable_eval (t j)).const_mul (a j)]
  simp [integral_const_mul,h.integral_eval]

theorem combo_variance (h : IsPreBrownianReal X P) (t : Fin m → ℝ≥0) (a : Fin m → ℝ) :
    ProbabilityTheory.variance (combo X t a) P = quadratic t a := by
  have hl := (h.isGaussianProcess.comp_right t).smul a
  have hm (i : Fin m) : MemLp (fun ω => a i * X (t i) ω) 2 P :=
    (hl.hasGaussianLaw_eval i).memLp_two
  refine (variance_fun_sum hm).trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left,covariance_const_mul_right,h.covariance_eval,NNReal.coe_min]
  ring

theorem combo_cf (h : IsPreBrownianReal X P) (t : Fin m → ℝ≥0) (a : Fin m → ℝ) :
    (∫ ω, phase (combo X t a ω) ∂P) = (Real.exp (-quadratic t a/2) : ℂ) := by
  have hg := combo_has_law h t a
  have he : charFun (P.map (combo X t a)) 1 = ∫ ω, phase (combo X t a ω) ∂P := by
    rw [charFun_apply_real,integral_map hg.aemeasurable
      (by apply Continuous.aestronglyMeasurable; fun_prop)]
    simp [phase]
  rw [←he,hg.map_eq_gaussianReal,combo_mean h,charFun_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg _ _),combo_variance h,Complex.ofReal_exp]
  simp [neg_div]

end PeresOne.Brownian
end
end PartRealBM

section PartPlaneBM

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PeresOne.Brownian
open Walk Observation

abbrev Path := ContinuousMap ℝ≥0 ℝ
abbrev Started := (ℝ × ℝ) × (Path × Path)
abbrev Sample := Started × Started

def U : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance probU : IsProbabilityMeasure U := by
  constructor
  simp [U,Real.volume_Icc]

def one (P : Measure Path) : Measure Started := (U.prod U).prod (P.prod P)
def two (P : Measure Path) : Measure Sample := (one P).prod (one P)

def law (P : Measure Path) [IsProbabilityMeasure P] : ProbabilityMeasure Sample :=
  ⟨two P,by unfold two one; infer_instance⟩

def position (ω : Started) (t : ℝ) : ℂ :=
  (ω.2.1 t.toNNReal : ℂ) + (ω.2.2 t.toNNReal : ℂ)*Complex.I +
    (ω.1.1 : ℂ) + (ω.1.2 : ℂ)*Complex.I

theorem position_cont (ω : Started) : Continuous (position ω) := by
  unfold position
  fun_prop

theorem position_eval (t : ℝ) : Continuous (fun ω : Started => position ω t) := by
  unfold position
  fun_prop

theorem starting_cf (z : ℂ) :
    (∫ x, phaseAt 0 z x ∂U.prod U) = squareCF 0 1 z := by
  have hi : Integrable (phaseAt 0 z) (U.prod U) :=
    (integrable_const (1:ℝ)).mono' (phaseAt_continuous _ _).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [integral_prod _ hi]
  simp only [U,integral_Icc_eq_integral_Ioc,squareCF,Quadrature.plane,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),Complex.ofReal_one,
    one_pow,div_one]

variable {P : Measure Path} [IsProbabilityMeasure P] {m : ℕ}
    (t : Fin m → ℝ≥0) (w : Fin m → ℂ)

def evaluate (s : ℝ≥0) (x : Path) := x s
def times (t : Fin m → ℝ≥0) := fun i => (t i : ℝ)
def values (ω : Started) := fun j => position ω (times t j)

theorem projection_eq (ω : Started) :
    dot (values t ω) w =
      inner ℝ (point 0 ω.1) (∑ j, w j) +
      (combo evaluate t (fun j => (w j).re) ω.2.1 +
       combo evaluate t (fun j => (w j).im) ω.2.2) := by
  rw [dot,inner_sum,combo,combo,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp [values,position,times,point,evaluate,Complex.inner]
  ring

theorem variance_eq :
    Walk.variance (times t) w =
      quadratic t (fun j => (w j).re) + quadratic t (fun j => (w j).im) := by
  rw [Walk.variance,quadratic,quadratic,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp [times,Complex.inner]
  ring

theorem one_cf (h : IsPreBrownianReal evaluate P) :
    (∫ ω, phase (dot (values t ω) w) ∂one P) = bmCF (squareCF 0 1) (times t) w := by
  let a (x : Path) := phase (combo evaluate t (fun j => (w j).re) x)
  let b (x : Path) := phase (combo evaluate t (fun j => (w j).im) x)
  simp_rw [projection_eq,phase_add]
  refine Eq.trans (integral_prod_mul (μ := U.prod U) (ν := P.prod P)
    (phaseAt 0 (∑ j,w j)) (fun y : Path × Path => a y.1 * b y.2)) ?_
  rw [starting_cf,integral_prod_mul a b,bmCF,variance_eq]
  unfold a b
  rw [combo_cf h,combo_cf h,←Complex.ofReal_mul,←Real.exp_add]
  congr 3
  ring

end PeresOne.Brownian
end
end PartPlaneBM

section PartPairBM

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PeresOne.Brownian
open Walk Observation

open Network.Model
variable {T : ℝ} {P : Measure Path} [IsProbabilityMeasure P]

def first (T : ℝ) (ω : Sample) (t : Horizon T) := position ω.1 t.val
def second (T : ℝ) (ω : Sample) (t : Horizon T) := position ω.2 t.val

theorem first_cont (ω : Sample) : Continuous (first T ω) :=
  (position_cont ω.1).comp continuous_subtype_val

theorem second_cont (ω : Sample) : Continuous (second T ω) :=
  (position_cont ω.2).comp continuous_subtype_val

theorem first_meas (t : Horizon T) : Measurable (fun ω => first T ω t) :=
  ((position_eval t.val).comp continuous_fst).measurable

theorem second_meas (t : Horizon T) : Measurable (fun ω => second T ω t) :=
  ((position_eval t.val).comp continuous_snd).measurable

theorem values_record (d : ℕ → Horizon T) (m : ℕ) (ω : Sample) :
    recordings d (first T) (second T) m ω =
    (values (fun j : Fin m => (d j.val).val.toNNReal) ω.1,
     values (fun j : Fin m => (d j.val).val.toNNReal) ω.2) := by
  ext j <;> simp [recordings,record,first,second,values,times,Real.coe_toNNReal _ (d _).property.1]

theorem records (h : IsPreBrownianReal evaluate P) (T : ℝ) :
    BrownianRecords (law P) (first T) (second T) 0 1 := by
  intro d m w
  let t : Fin m → ℝ≥0 := fun j => (d j.val).val.toNNReal
  have he : times t = fun j => (d j.val).val := by
    funext j
    exact Real.coe_toNNReal _ (d j.val).property.1
  rw [cf,ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable
      (recordings_measurable d _ _ first_meas second_meas m)
      (by apply Continuous.stronglyMeasurable; unfold dot phase; fun_prop)]
  simp_rw [values_record,phase_add]
  have : IsProbabilityMeasure (one P) := by unfold one; infer_instance
  refine Eq.trans (integral_prod_mul (μ := one P) (ν := one P)
    (fun x => phase (dot (values t x) w.1)) (fun x => phase (dot (values t x) w.2))) ?_
  rw [one_cf t w.1 h,one_cf t w.2 h,he]

def hitEvent (T : ℝ) (K : Set (Set ℂ)) := both (first T) (second T) K

def windows (ω : Started) (T : ℝ) := position ω '' Set.Icc 0 T

theorem hitEvent_eq (T : ℝ) (K : Set (Set ℂ)) :
    hitEvent T K = {ω : Sample | ∃ C ∈ K, C ⊆ windows ω.1 T ∩ windows ω.2 T} := by
  ext ω
  have hw (x : Started) : Set.range (fun t : Horizon T => position x t.val) =
      windows x T := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  have hx : Set.range (first T ω) = windows ω.1 T := hw _
  have hy : Set.range (second T ω) = windows ω.2 T := hw _
  simp only [hitEvent,both,Set.mem_ofPred_eq,hx,hy,Set.subset_inter_iff]

end PeresOne.Brownian
end
end PartPairBM
end ArchiveBrownianLaw

section ArchiveImplication
section PartFromBM

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PeresOne.Brownian
open Walk Observation

open Network Network.Model

variable {J : Type*} [Fintype J]
    {P : Measure Path} [IsProbabilityMeasure P] {K : Set (Set ℂ)}
    {T R r a p : ℝ} {Ms : ℕ → Model J ℂ} (Ls : ∀ i, (Ms i).GridTrial)

theorem brownian_seed (hP : IsBrownianReal evaluate P) (hT : 0 ≤ T)
    (hR : 0 < R) (hb : 8*(T+1) ≤ p*R^2)
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (ha : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, a + 2*r ≤ dist x y)
    (hp : p < (Brownian.two P).real (hitEvent T K)) (hp0 : 0 < p)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hU : ∀ i, ((Ls i).plan T).Square 0 1)
    (hi : ∀ᶠ i in atTop, Nonempty ((Ls i).Inside R r a)) :
    ∀ᶠ i in atTop, p/8 ≤ (Ms i).onePair K := by
  have he := grid_seed Ls (by norm_num : (0:ℝ) < 1) hT hR hb hk hr ha
    first_cont second_cont first_meas second_meas (records hP.toIsPreBrownianReal T)
    hp hp0.le hh hU hi
  rw [show seedMass 1 p = p/8 by unfold seedMass; ring] at he
  exact he

theorem factor_le {H : ℝ} (hp : p < (Brownian.two P).real (hitEvent T K)) (hp0 : 0 < p) :
    factor H (p/8) ≤ 1 := by
  have hp1 := hp.trans_le (show (Brownian.law P : Measure Sample).real (hitEvent T K) ≤ 1
    from measureReal_le_one)
  have h1 : Real.exp (-(H^2/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ p/8)
    (pow_le_one₀ (Real.exp_pos _).le h1 (n := 2))).trans (by linarith)

theorem brownian_to_mesh (hP : IsBrownianReal evaluate P) (hT : 0 ≤ T)
    (hR : 0 < R) (hb : 8*(T+1) ≤ p*R^2)
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (ha : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, a + 2*r ≤ dist x y)
    (hp : p < (Brownian.two P).real (hitEvent T K)) (hp0 : 0 < p)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hU : ∀ i, ((Ls i).plan T).Square 0 1)
    (hi : ∀ᶠ i in atTop, Nonempty ((Ls i).Inside R r a))
    {μ : ProbabilityMeasure (Twin J)} {A : J → J → ℝ}
    {q : J → ℂ → Prop} {N : ℕ} {B C H : ℝ}
    (hμ : GaussianTwin μ (twinQuad A)) (hm : Consistent Ms A)
    (hC : 0 ≤ C) (hs : ∀ᶠ n in atTop, (Ms n).Setup q N B C H) (k : ℕ) :
    (μ : Measure (Twin J)).real (MeshEvent K q (allowance B H k))ᶜ ≤
      (1 - factor H (p/8))^k + 4*C*(1/2:ℝ)^N :=
  finite_block hμ (hm.matrix_limit hs) hC (factor_le hp hp0) hs
    (brownian_seed Ls hP hT hR hb hk hr ha hp hp0 hh hU hi).frequently k

end PeresOne.Brownian
end
end PartFromBM

section PartRawCover

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PeresOne.Brownian
open Walk Observation

open Set Metric

def event : Set Sample :=
  {z | ∃ C : Set ℂ, C ⊆ windows z.1 1 ∩ windows z.2 1 ∧
    IsCompact C ∧ IsConnected C ∧ ¬ C.Subsingleton}

def large (m : ℕ) : Set (Set ℂ) :=
  {C | C ⊆ closedBall (0:ℂ) (m+1:ℝ) ∧ IsCompact C ∧ IsConnected C ∧
    ∃ x ∈ C, ∃ y ∈ C, 1/((m:ℝ)+1) ≤ dist x y}

theorem large_mono : Monotone large := by
  intro m n h C hc
  obtain ⟨hs,hk,hl,x,hx,y,hy,hd⟩ := hc
  have he : (m:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.succ_le_succ h
  exact ⟨hs.trans (closedBall_subset_closedBall he),hk,hl,x,hx,y,hy,
    (one_div_le_one_div_of_le (by positivity) he).trans hd⟩

theorem extract_large {C : Set ℂ} (hk : IsCompact C) (hc : IsConnected C)
    (hne : ¬ C.Subsingleton) : ∃ n, C ∈ large n := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hne
  have hd := dist_pos.mpr hxy
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (continuousOn_id (α := ℂ))
  obtain ⟨m,hm⟩ := exists_nat_gt (max b (1/dist x y))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  refine ⟨m,?_,hk,hc,x,hx,y,hy,?_⟩
  · intro z hz
    exact mem_closedBall_zero_iff.mpr ((hb z hz).trans (by linarith))
  · rw [div_le_iff₀ (by positivity)]
    have he := (div_lt_iff₀ hd).mp h₂
    linarith only [hd,he]

theorem event_eq :
    event = ⋃ m, hitEvent 1 (large m) := by
  ext ω
  rw [mem_iUnion]
  simp_rw [hitEvent_eq]
  constructor
  · rintro ⟨C,hC,hk,hc,hne⟩
    obtain ⟨m,hm⟩ := extract_large hk hc hne
    exact ⟨m,C,hm,hC⟩
  · rintro ⟨m,C,⟨_,hk,hc,x,hx,y,hy,hd⟩,hC⟩
    exact ⟨C,hC,hk,hc,Set.not_subsingleton_iff.mpr
      ⟨x,hx,y,hy,dist_pos.mp (lt_of_lt_of_le (by positivity) hd)⟩⟩

theorem event_seed {P : Measure Path} [IsProbabilityMeasure P] (hp : 0 < two P event) :
    ∃ m, ∃ p : ℝ, 0 < p ∧ p < (two P).real (hitEvent 1 (large m)) := by
  rw [event_eq] at hp
  obtain ⟨m,hm⟩ := exists_measure_pos_of_not_measure_iUnion_null hp.ne'
  have ht := measure_ne_top (law P : Measure Sample) (hitEvent 1 (large m))
  have he : 0 < (two P).real (hitEvent 1 (large m)) :=
    ENNReal.toReal_pos hm.ne' ht
  exact ⟨m,_,half_pos he,half_lt_self he⟩

end PeresOne.Brownian
end
end PartRawCover

section PartUniformSeed

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PeresOne.Brownian
open Walk Observation

open Network Network.Model

def Evidence (K : Set (Set ℂ)) (a R p : ℝ) : Prop :=
  0 < a ∧ 0 < R ∧ 0 < p ∧ p ≤ 1 ∧
  ∀ (J : Type) [Fintype J] (Ms : ℕ → Model J ℂ) (Ls : ∀ i, (Ms i).GridTrial)
    (r : ℝ), 0 < r → r ≤ a/2 →
    Tendsto (fun i => (Ls i).h) atTop (𝓝 0) →
    (∀ i, ((Ls i).plan 1).Square 0 1) →
    (∀ᶠ i in atTop, Nonempty ((Ls i).Inside R r a)) →
    ∀ᶠ i in atTop, p/8 ≤ (Ms i).onePair K

variable {P : Measure Path} [IsProbabilityMeasure P] {K : Set (Set ℂ)}
  {a R p : ℝ}

theorem evidence_of_cover (hP : IsBrownianReal evaluate P)
    (hk : ∀ C ∈ K, IsCompact C) (ha : 0 < a)
    (hd : ∀ C ∈ K, ∃ x ∈ C, ∃ y ∈ C, 2*a ≤ dist x y)
    (hp : p < (Brownian.two P).real (hitEvent 1 K)) (hp0 : 0 < p) :
    Evidence K a (4 / Real.sqrt p) p := by
  have hp1 := hp.trans_le (show (Brownian.law P : Measure Sample).real (hitEvent 1 K) ≤ 1
    from measureReal_le_one)
  have hR : 0 < 4 / Real.sqrt p := by positivity
  have hb : 8*((1:ℝ)+1) ≤ p*(4 / Real.sqrt p)^2 := by
    rw [div_pow,Real.sq_sqrt hp0.le]
    field_simp
    norm_num
  refine ⟨ha,hR,hp0,hp1.le,?_⟩
  intro J _ Ms Ls r hr hra hh hU hi
  refine brownian_seed Ls hP (by norm_num) hR hb hk hr ?_ hp hp0 hh hU hi
  intro C hC
  obtain ⟨x,hx,y,hy,hxy⟩ := hd C hC
  exact ⟨x,hx,y,hy,by linarith⟩

theorem evidence_of_event (hP : IsBrownianReal evaluate P) (hp : 0 < Brownian.two P event) :
    ∃ (m : ℕ) (a R p : ℝ), Evidence (large m) a R p := by
  obtain ⟨m,p,hp0,hp⟩ := event_seed hp
  let a := 1/((m:ℝ)+1)/2
  refine ⟨m,a,4 / Real.sqrt p,p,evidence_of_cover hP (fun _ h => h.2.1)
    (by unfold a; positivity) ?_ hp hp0⟩
  intro C hc
  obtain ⟨x,hx,y,hy,hd⟩ := hc.2.2.2
  exact ⟨x,hx,y,hy,by unfold a; linarith⟩

theorem Evidence.block (h : Evidence K a R p)
    {J : Type} [Fintype J] {Ms : ℕ → Model J ℂ} (Ls : ∀ i, (Ms i).GridTrial)
    {r : ℝ} (hr : 0 < r) (hra : r ≤ a/2)
    (hh : Tendsto (fun i => (Ls i).h) atTop (𝓝 0))
    (hU : ∀ i, ((Ls i).plan 1).Square 0 1)
    (hi : ∀ᶠ i in atTop, Nonempty ((Ls i).Inside R r a))
    {μ : ProbabilityMeasure (Twin J)} {A : J → J → ℝ}
    {q : J → ℂ → Prop} {N : ℕ} {B C H : ℝ}
    (hμ : GaussianTwin μ (twinQuad A)) (hm : Consistent Ms A)
    (hC : 0 ≤ C) (hs : ∀ᶠ n in atTop, (Ms n).Setup q N B C H) (k : ℕ) :
    (μ : Measure (Twin J)).real (MeshEvent K q (allowance B H k))ᶜ ≤
      (1 - factor H (p/8))^k + 4*C*(1/2:ℝ)^N := by
  obtain ⟨_,_,hp,hp1,hseed⟩ := h
  have h1 : Real.exp (-(H^2/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ht : factor H (p/8) ≤ 1 := (mul_le_of_le_one_left (by positivity : 0 ≤ p/8)
    (pow_le_one₀ (Real.exp_pos _).le h1 (n := 2))).trans (by linarith)
  exact finite_block hμ (hm.matrix_limit hs) hC ht hs
    (hseed J Ms Ls r hr hra hh hU hi).frequently k

end PeresOne.Brownian
end
end PartUniformSeed
end ArchiveImplication
