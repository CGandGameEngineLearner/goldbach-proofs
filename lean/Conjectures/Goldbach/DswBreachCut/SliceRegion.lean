import Conjectures.Goldbach.DswBreachCut.SieveSmooth

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


def interval (n : ℕ) (x y : ℝ) :=
  (range (n+1)).filter fun i : ℕ => x*n ≤ (i:ℝ) ∧ (i:ℝ) ≤ y*n

def margin (x X y Y : ℝ) :=
  min (min (y-X) (3-(5*Y+2*X))) (min (14*x+8*y-9) (x+6*y-3))

lemma margin_pos {x X y Y : ℝ} (h₁ : X < y) (h₂ : 5*Y+2*X < 3)
    (h₃ : 14*x+8*y > 9) (h₄ : x+6*y > 3) : 0 < margin x X y Y :=
  lt_min (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂))
    (lt_min (sub_pos.mpr h₃) (sub_pos.mpr h₄))

lemma nat_region {x X y Y : ℝ} (he : 1 ≤ E)
    (hm : 200000000*(E:ℝ) ≤ margin x X y Y * n)
    (hu : u ∈ interval n x X) (hv : v ∈ interval n y Y) : Region n u v (2*E) := by
  obtain ⟨_,hu,hU⟩ := mem_filter.mp hu
  obtain ⟨_,hv,hV⟩ := mem_filter.mp hv
  have ha : margin x X y Y ≤ y-X := (min_le_left _ _).trans (min_le_left _ _)
  have hb : margin x X y Y ≤ 3-(5*Y+2*X) := (min_le_left _ _).trans (min_le_right _ _)
  have hc : margin x X y Y ≤ 14*x+8*y-9 := (min_le_right _ _).trans (min_le_left _ _)
  have hd : margin x X y Y ≤ x+6*y-3 := (min_le_right _ _).trans (min_le_right _ _)
  have lift := fun {r : ℝ} (hr : margin x X y Y ≤ r) =>
    hm.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n))
  constructor
  · omega
  · exact_mod_cast (show (u:ℝ)+100000000*(2*(E:ℝ)) ≤ v by linarith only [hU,hv,lift ha])
  · exact_mod_cast (show 5*(v:ℝ)+2*u+100000000*(2*(E:ℝ)) ≤ 3*n by linarith only [hU,hV,lift hb])
  · exact_mod_cast (show 9*(n:ℝ)+100000000*(2*(E:ℝ)) ≤ 14*u+8*v by linarith only [hu,hv,lift hc])
  · exact_mod_cast (show 3*(n:ℝ)+100000000*(2*(E:ℝ)) ≤ u+6*v by linarith only [hu,hv,lift hd])

def level (η : ℝ) (n : ℕ) := ⌈η*n⌉₊

lemma all_regions {x X y Y : ℝ} (hm : 0 < margin x X y Y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ interval n y Y, ∀ u ∈ interval n x X,
      Region n u v (2*level η n) := by
  let η := margin x X y Y / 400000000
  have hη : 0 < η := by unfold η;positivity
  refine ⟨η,hη,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/η))] with n hn
  have hle : 1 ≤ η*n := by rw [mul_comm];exact (div_le_iff₀ hη).mp hn
  have hu : (level η n:ℝ) < η*n+1 := Nat.ceil_lt_add_one (by linarith)
  refine fun v hv u hu' => nat_region ?_ ?_ hu' hv
  · exact_mod_cast (hle.trans (Nat.le_ceil (η*n)))
  have hv' : margin x X y Y = 400000000 * η := by unfold η;ring
  rw [hv']
  linarith only [hu,hle]


end DswBreach.Types
