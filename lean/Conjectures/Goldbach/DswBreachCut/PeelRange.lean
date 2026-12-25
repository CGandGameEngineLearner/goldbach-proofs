import Conjectures.Goldbach.DswBreachCut.TypedColor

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


open DswBreach.Affine (cutoff)

def boundary (n u v : ℕ) : ℕ := (3*n-(5*u+v))/3

structure Parameters (n u v H c d w l E : ℕ) : Prop where
  region : Region n u v (2*E)
  short : w ≤ E
  low : l ≤ E
  first : d+w = u
  second : c+v = n
  phase : l+c = d+H

lemma bounds (a : Region n u v (2*E)) :
    3*boundary n u v < n-u ∧ boundary n u v < 2*cutoff n v E ∧
      n < 10*cutoff n v E ∧ 3*n ≤ 3*boundary n u v + 5*u+v+2 ∧ 0 < E := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := a
  unfold boundary cutoff
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

lemma bound_card {j : ℕ} (h : ∀ y ∈ ds, j ≤ y) : ds.card*j ≤ ds.sum := by
  induction ds using Multiset.induction_on with
  | empty => simp
  | @cons a ds ih =>
    rw [Multiset.card_cons,Multiset.sum_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (h a (Multiset.mem_cons_self ..))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

lemma Parameters.cut (p : Parameters n u v H c d w l E) (he : ds.sum+u=n)
    (hr : DswBreach.residual (boundary n u v) ds ≠ 0) :
    ∃ α β, ds = α+β ∧ Refined.Residual n u v α.sum β.sum H d c w l E := by
  have h₀ := bounds p.region
  have h₁ : 3*(boundary n u v:ℝ) < ds.sum := by
    exact_mod_cast (show 3*boundary n u v < ds.sum by omega)
  obtain ⟨α,β,hab,hα,hβ⟩ := split_residual (Nat.cast_nonneg _) h₁ hr
  have ha : boundary n u v < α.sum := by exact_mod_cast hα
  rw [hab,Multiset.sum_add] at he
  exact ⟨α,β,hab,p.region,p.short,p.low,hβ,he,p.first,p.second,p.phase,by omega⟩

lemma sub_rough {j : ℕ} (h : ∀ y ∈ α+β, j ≤ y) :
    (∀ y ∈ α, j ≤ y) ∧ (∀ y ∈ β, j ≤ y) :=
  ⟨fun y hy => h y (Multiset.mem_add.mpr (Or.inl hy)),
   fun y hy => h y (Multiset.mem_add.mpr (Or.inr hy))⟩

lemma ten (a : Region n u v (2*E)) (he : ds.sum+u=n)
    (hd : ∀ y ∈ ds, cutoff n v E ≤ y) :
    ds.card ≤ 10 ∧ ∀ y ∈ ds, (1/20:ℝ)*n < (y:ℝ) := by
  have h := (bounds a).2.2.1
  constructor
  · by_contra! h'
    have := (Nat.mul_le_mul_right (cutoff n v E) h'.le).trans (bound_card hd)
    omega
  intro y hy
  have h₁ := hd y hy
  have h₂ : (n:ℝ) < 10*(y:ℝ) := by exact_mod_cast (show n < 10*y by omega)
  linarith only [h₂,Nat.cast_nonneg n (α := ℝ)]

theorem type_estimate (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v H c d E : ℕ} {W T h : F[X]} {a : F},
      Parameters n u v H c d W.natDegree T.natDegree E →
      η*n ≤ E → T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      IsCoprime h W →
      ∀ ds : Multiset ℕ, ds.sum+u=n → (∀ y ∈ ds, cutoff n v E ≤ y) →
      DswBreach.residual (boundary n u v) ds ≠ 0 →
      ∀ g : M F c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
        ‖∑ B ∈ part (h*W) ds, kernel c d H W T h g B‖ ≤
          (2:ℝ)^10 * ((Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(ds.sum+c)) := by
  filter_upwards [Refined.residual F ho (κ := 1/20) (by norm_num) (by norm_num) hη] with n hest
  intro u v H c d E W T h a p he ht hw ha hh hs hc ds hd hds hr g hg
  obtain ⟨α,β,rfl,hAB⟩ := p.cut hd hr
  obtain ⟨hc₁,hc₂⟩ := ten p.region hd hds
  rw [Multiset.card_add,add_comm] at hc₁
  rw [Multiset.sum_add,add_comm α.sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc₁) (by positivity))
  rw [add_comm β.card]
  refine from_colors _ _ _ _ ?_
  intro R
  rw [← colored]
  exact hest hAB he ht hw ha hh hs hc
    (family_admissible (dvd_mul_right h W) (sub_rough hds).1 R) β
    (fun y hy => hc₂ y (Multiset.mem_add.mpr (Or.inr hy))) (color (h*W) R)
    (fun P => by unfold color;split <;> simp)
    (fun P hp => by unfold color at hp;split at hp <;> tauto) g hg

end DswBreach.Types
