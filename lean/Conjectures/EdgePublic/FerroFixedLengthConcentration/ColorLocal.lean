import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorAdaptive
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorBlocks
import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorCore

noncomputable section
namespace FTOD.FLC
open Finset FixedClock Equiv
open scoped Classical Topology

variable {l D : ℕ} {β t : ℝ}

def avgSpin (β t : ℝ) (f : Spins l D → X l → ℝ) (x : X l) :=
  ∑ u, ((∑ p, joint β t p u) / part l β t) * f u x

namespace Color
open FixedClock.Spin CD Filter

variable {A B : Finset Z} {c : X l → Hue A} {ε d : ℝ}

def Reads (B : Finset Z) (f : Spins l D → X l → ℝ) : Prop :=
  ∀ u v : Spins l D, ∀ x : X l, (∀ i : T D, ∀ z ∈ B, u i (x + md l z) = v i (x + md l z)) →
    f u x = f v x

def board (A : Finset Z) (u : Spins l D) (x : X l) (p : Zone D A) :=
  u p.1 (x + md l p.2.val)

def translate (A : Finset Z) (f : Spins l D → X l → ℝ) (x : X l)
    (v : Zone D A → Bool) : ℝ :=
  if h : ∃ u : Spins l D, board A u x = v then f h.choose x else 0

lemma translate_abs {f : Spins l D → X l → ℝ} (hf : ∀ u x, |f u x| ≤ 1)
    (x : X l) (v : Zone D A → Bool) : |translate A f x v| ≤ 1 := by
  unfold translate
  split
  · exact hf _ _
  norm_num

lemma translate_board {f : Spins l D → X l → ℝ} (hr : Reads B f)
    (hA : ∀ z ∈ B, ∃ a : A, md l a.val = md l z)
    (u : Spins l D) (x : X l) : translate A f x (board A u x) = f u x := by
  have h : ∃ v : Spins l D, board A v x = board A u x := ⟨u,rfl⟩
  rw [translate,dite_eq_left h]
  refine hr _ _ x ?_
  intro i z hz
  obtain ⟨a,ha⟩ := hA z hz
  rw [← ha]
  exact congrFun h.choose_spec (i,a)

def Menu (D : ℕ) (A : Finset Z) (ε d : ℝ) :=
  Ready (Zone D A) (ε/extent A) d

lemma menu_ready (D : ℕ) (B : Finset Z) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ A ∈ B.powerset, Menu D A ε d := by
  refine (eventually_all_finite B.powerset.finite_toSet).mpr ?_
  intro A _
  exact ready_eventually _ (div_pos he (by unfold extent; positivity))

lemma window_estimate (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1)
    (hi : Set.InjOn (md l) A) (hc : Distinct A c univ) (j : Hue A) :
    Window (sliceLaw l D β t)
      (fun u (x : Part c j) => board A u x.val) (rate D t) := by
  unfold Window
  have hh := (sliceLaw_good (D:=D) hb ht ht' l).sub (picks_inj (D:=D) hi hc j)
  have he : (fun u i => flatten l D u (picks D c j i)) =
      (fun u (p : Part c j × Zone D A) => board A u p.1.val p.2) := rfl
  rw [he] at hh
  exact hh

lemma functional {U : Type} [Fintype U] (e : U → X l)
    (hA : ∀ z ∈ B, ∃ a : A, md l a.val = md l z)
    (hm : Menu D A ε d)
    {f : Spins l D → X l → ℝ} (hf : ∀ u x, |f u x| ≤ 1) (hr : Reads B f)
    {w : Spins l D → ℝ} (hp : Window w (fun u j => board A u (e j)) t) :
    Calm w (fun u j => f u (e j)) (ε/extent A) (d*t) := by
  unfold Menu at hm
  have hs := hm hp
    (fun x => translate A f (e x))
    (fun x => translate_abs hf (e x))
  have heq : (fun u x => translate A f (e x) (board A u (e x))) =
      fun u x => f u (e x) := by funext u x; exact translate_board hr hA u (e x)
  rw [heq] at hs
  exact hs

lemma class_estimate (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1)
    (hi : Set.InjOn (md l) A) (hA : ∀ z ∈ B, ∃ a : A, md l a.val = md l z)
    (hc : Distinct A c univ) (hm : Menu D A ε d)
    {f : Spins l D → X l → ℝ} (hf : ∀ u x, |f u x| ≤ 1) (hr : Reads B f) (j : Hue A) :
    Calm (sliceLaw l D β t) (fun u (x : Part c j) => f u x.val) (ε/extent A) (d*rate D t) := by
  exact functional (fun x : Part c j => x.val) hA hm hf hr
    (window_estimate hb ht ht' hi hc j)

end Color

end FTOD.FLC
