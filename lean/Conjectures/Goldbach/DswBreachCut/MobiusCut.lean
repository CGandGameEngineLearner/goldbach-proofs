import Conjectures.Goldbach.DswBreachCut.PeelTotal

/- Counting the peeled factors as in the earlier DswBreachCut ShortWeights. -/
namespace DswBreach

open Multiset
noncomputable section

theorem at_empty (c : Multiset ℕ) (f : Multiset ℕ → ℝ)
    (hf : ∀ s ≤ c, s ≠ 0 → f s = 0) :
    (c.powerset.map f).sum = f 0 := by
  induction c using Multiset.induction_on with
  | empty => simp
  | @cons p c ih =>
    rw [powerset_cons, map_add, sum_add, map_map]
    have he : c.powerset.map (f ∘ Multiset.cons p) = c.powerset.map (fun _ => (0 : ℝ)) := by
      apply Multiset.map_congr rfl
      intro s hs
      exact hf _ (cons_le_cons p (mem_powerset.mp hs)) cons_ne_zero
    rw [he, ih (fun s hs => hf s (hs.trans (le_cons_self c p)))]
    simp

theorem weight_floor {c : Multiset ℕ} {d : ℝ} (hd : ∀ p ∈ c, d ≤ (p : ℝ)) :
    (c.card : ℝ) * d ≤ c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | @cons p c ih =>
    rw [card_cons, sum_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add (hd p (mem_cons_self _ _)) (ih fun x hx => hd x (mem_cons_of_mem hx))

theorem short_count {c : Multiset ℕ} {d T : ℝ} (ht : 0 ≤ T) (htd : T < 2*d)
    (hd : ∀ p ∈ c, d ≤ (p : ℝ)) :
    short T c = -1 + 2 * (c.countP (fun p => (p : ℝ) ≤ T) : ℝ) := by
  induction c using Multiset.induction_on with
  | empty => simp [short, ht]
  | @cons p c ih =>
    have hd' : ∀ x ∈ c, d ≤ (x : ℝ) := fun x hx => hd x (mem_cons_of_mem hx)
    have he := ih hd'
    unfold short at he ⊢
    rw [powerset_cons, map_add, sum_add, map_map, neg_add, he]
    rw [at_empty c _ ?_]
    · simp only [Function.comp_def, sum_cons, sum_zero, add_zero, card_cons, card_zero,
        zero_add, pow_one]
      by_cases hp : (p : ℝ) ≤ T <;> simp [hp]
      ring
    · intro s hs hs0
      have hd'' : ∀ x ∈ s, d ≤ (x : ℝ) := fun x hx => hd' x (Multiset.mem_of_le hs hx)
      have hc : 1 ≤ (s.card : ℝ) := by exact_mod_cast (card_pos.mpr hs0)
      have hsum := le_trans (le_mul_of_one_le_left (by linarith : 0 ≤ d) hc) (weight_floor hd'')
      simp only [Function.comp_def]
      refine ite_eq_right ?_
      rw [sum_cons, Nat.cast_add]
      linarith [hd p (mem_cons_self _ _)]


end
end DswBreach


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

def mainWeight (b : ℕ) (P : F[X]) : ℂ :=
  -1 + 2 * ((shape P).countP (fun y => (y:ℝ) ≤ b):ℂ)

lemma weight_eq (a : Region n u v (2*E)) (hp : P ∈ large Q n u (cutoff n v E)) :
    dswMu F P - mainWeight (boundary n u v) P =
      (DswBreach.residual (boundary n u v) (shape P):ℂ) := by
  have hd := (mem_filter.mp hp).2.2.2
  have ht : (boundary n u v:ℝ) < 2*(cutoff n v E:ℝ) := by
    exact_mod_cast (bounds a).2.1
  rw [DswBreach.residual,short_count (by positivity) ht
    (fun y hy => by exact_mod_cast hd y hy)]
  simp [dswMu,mainWeight,shape]

theorem mobius_cut (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {u v H c d E : ℕ} {W T h : F[X]} {a : F},
      Parameters n u v H c d W.natDegree T.natDegree E →
      η*n ≤ E → T.Monic → W.Monic → a ≠ 0 → h ≠ 0 → h-C (1-a)*X^n ∈ dswV F n →
      IsCoprime h W →
      ∀ g : M F c → ℂ, (∀ A, ‖g A‖ ≤ 1) →
        ‖(∑ B ∈ large (h*W) n u (cutoff n v E),
          dswMu F B * kernel c d H W T h g B) -
          ∑ B ∈ large (h*W) n u (cutoff n v E),
            mainWeight (boundary n u v) B * kernel c d H W T h g B‖ ≤
          ((n:ℝ)+2)^10 * ((1+2^10*2^10) *
            (2^10 * ((Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(n-u+c)))) := by
  filter_upwards [residual_total F ho hη] with n hest
  intro u v H c d E W T h a p he ht hw ha hh hs hc g hg
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (hest p he ht hw ha hh hs hc g hg)
  intro B hB
  rw [← sub_mul,weight_eq p.region hB]

end DswBreach.Types
