import Conjectures.Goldbach.DswBreachCut.TypedFibres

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


def kernel (c d H : ℕ) (W T h : F[X]) (g : M F c → ℂ) (B : F[X]) :=
  ∑ A ∈ univ.filter (fun A : M F c => IsCoprime h (T*A.val)),
    g A * Fourth.centered d H (T*A.val) h (B*W) 1

lemma expand (d H Y : ℕ) (W T h : F[X]) (S : Finset (M F z)) (β : Multiset ℕ)
    (f : F[X] → ℂ) (g : M F c → ℂ) :
    Affine.total c Y d H S W T h β f g =
      ∑ P ∈ S, ∑ U ∈ Fourth.den F Y β, Affine.factor f U *
        kernel c d H W T h g (P.val*U) := by
  rw [Affine.total,Fourth.outer,sum_product,sum_comm]
  refine sum_congr rfl fun P _ => ?_
  unfold Fourth.discrepancy
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [kernel,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [Affine.factor,mul_left_comm (g A)]
  simp only [Fourth.centered,mul_one,mul_right_comm P.val W U]

def color (Q : F[X]) (R : Finset F[X]) (P : F[X]) : ℂ :=
  if P ∈ R ∧ IsCoprime P Q then 1 else 0

omit [Fintype F] in
lemma color_eq (Q U : F[X]) (R : Finset F[X]) (hu : U.Monic) :
    Affine.factor (color Q R) U =
      if factorSet U ⊆ R ∧ IsCoprime U Q then 1 else 0 := by
  by_cases ht : factorSet U ⊆ R ∧ IsCoprime U Q
  · rw [ite_eq_left ht,Affine.factor]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hx
    have he : P ∈ factorSet U := Multiset.mem_toFinset.mpr hp
    exact ite_eq_left ⟨ht.1 he,ht.2.of_isCoprime_of_dvd_left ((mem_factorSet hu.ne_zero).mp he).2.2⟩
  rw [ite_eq_right ht]
  by_contra he
  have hs (P : F[X]) (hp : color Q R P ≠ 0) : P ∈ R ∧ IsCoprime P Q :=
    of_not_not fun hn => hp (ite_eq_right hn)
  refine ht ⟨?_,Affine.factor_unit hu (fun P hp => (hs P hp).2) he⟩
  intro P hp
  apply (hs P ?_).1
  intro h0
  apply he
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
    ⟨P,Multiset.mem_toFinset.mp hp,h0⟩)

def family (Q : F[X]) (α : Multiset ℕ) (R : Finset F[X]) : Finset (M F α.sum) :=
  univ.filter fun P => P.val ∈ part Q α ∧ Disjoint (factorSet P.val) R

lemma family_admissible {j : ℕ} (hQ : h ∣ Q) (ha : ∀ y ∈ α, j ≤ y) (R : Finset F[X]) :
    Overlap.admissible (family Q α R) j h :=
  fun _ hp => part_sealed (mem_filter.mp hp).2.1 ha hQ

lemma color_sum (Q : F[X]) (β : Multiset ℕ) (R : Finset F[X]) (f : F[X] → ℂ) :
    (∑ U ∈ Fourth.den F β.sum β, Affine.factor (color Q R) U * f U) =
      ∑ U ∈ part Q β, if factorSet U ⊆ R then f U else 0 := by
  rw [part,sum_filter]
  refine sum_congr rfl fun U hu => ?_
  have hm := (mem_dswM_iff.mp (mem_filter.mp hu).1).1
  rw [color_eq Q U R hm]
  by_cases h₁ : factorSet U ⊆ R <;> by_cases h₂ : IsCoprime U Q <;> simp [h₁,h₂]

lemma colored (d H : ℕ) (W T h : F[X]) (α β : Multiset ℕ) (R : Finset F[X]) (g : M F c → ℂ) :
    Affine.total c β.sum d H (family (h*W) α R) W T h β (color (h*W) R) g =
      ∑ P ∈ part (h*W) α, ∑ U ∈ part (h*W) β,
        if factorSet U ⊆ R ∧ Disjoint (factorSet P) R
        then kernel c d H W T h g (P*U) else 0 := by
  rw [expand]
  let Q := h*W
  let L := fun P : F[X] => ∑ U ∈ part Q β, if factorSet U ⊆ R then
    kernel c d H W T h g (P*U) else 0
  calc
    _ = ∑ P ∈ (part Q α).filter (fun P => Disjoint (factorSet P) R), L P := by
      refine sum_bij (fun P _ => P.val) (fun _ hp => mem_filter.mpr (mem_filter.mp hp).2)
        (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
      · intro P hp
        exact ⟨⟨P,part_degree (mem_filter.mp hp).1⟩,
          mem_filter.mpr ⟨mem_univ _,mem_filter.mp hp⟩,rfl⟩
      intro P _
      exact color_sum Q β R (fun U => kernel c d H W T h g (P.val*U))
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun P _ => ?_
      by_cases he : Disjoint (factorSet P) R <;> simp [L,Q,he]


lemma from_colors (Q : F[X]) (α β : Multiset ℕ) (f : F[X] → ℂ) {Z : ℝ}
    (hb : ∀ R : Finset F[X], ‖∑ P ∈ part Q α, ∑ U ∈ part Q β,
        if factorSet U ⊆ R ∧ Disjoint (factorSet P) R then f (P*U) else 0‖ ≤ Z) :
    ‖∑ B ∈ part Q (α+β), f B‖ ≤ (2:ℝ)^(α.card+β.card)*Z := by
  have hs := DswBreach.separate (part Q α) (part Q β) factorSet factorSet
    (fun _ hu => part_card hu) (fun _ hp => part_card hp) (fun P U => f (P*U)) hb
  rw [add_comm β.card] at hs
  have hm : (1:ℝ) ≤ choices α β := by exact_mod_cast choices_pos α β
  apply le_trans (b := ‖(choices α β:ℂ)*(∑ B ∈ part Q (α+β), f B)‖)
  · rw [norm_mul,Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) hm
  rw [← uniform,split,sum_filter,sum_product]
  apply le_trans _ hs
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun P _ => sum_congr rfl fun U _ => ?_
  exact ite_congr (propext disjoint_comm) (fun _ => rfl) (fun _ => rfl)

end DswBreach.Types
