import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.ModelPin
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.ModelNormal
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.ModelTorus

namespace TSModel
open TS
variable {R : Type} [Field R]

set_option maxHeartbeats 400000 in
theorem swaptab (a : Weight) (ha : a = d ∨ a = -d) (t : Fin 2 → Rˣ) :
    (swap : GLtop R).val.val * tab t * (swap : GLtop R).val.inv =
      tab (fun i => t i / ch t a ^ a i) := by
  have ht : (fun i => t i / ch t a ^ a i) = ![t 1,t 0] := by
    funext i
    apply Units.ext
    rcases ha with rfl|rfl <;> fin_cases i <;>
      simp [ch,d,Fin.prod_univ_two,div_eq_mul_inv] <;> field_simp
  rw [ht,tab_eq,tab_eq]
  change !![(0:R),1;1,0] * _ * !![(0:R),1;1,0] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp [Matrix.diagonal_apply]

set_option maxHeartbeats 400000 in
theorem rootsGL (R : Type) [Field R] [Infinite R] (a b : Weight) :
    (a,b) ∈ D ↔ (a ≠ 0 ∧ ∃ A : M R, GLpin a A) ∧ (∑ i, a i * b i) = 2 ∧
      ∃ g ∈ (⊤ : Subgroup (M R)ˣ), ∀ t,
        g.val * tab t * g.inv = tab (fun i => t i / ch t a ^ b i) := by
  simp only [D,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  have hd : d ≠ 0 := by
    intro h
    have he := congrFun h 0
    simp [d] at he
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨⟨hd,_,pin_d⟩, by simp [d,Fin.sum_univ_two],
        (swap : GLtop R).val,Subgroup.mem_top _,swaptab d (Or.inl rfl)⟩
    · exact ⟨⟨neg_ne_zero.mpr hd,_,pin_nd⟩, by simp [d,Fin.sum_univ_two],
        (swap : GLtop R).val,Subgroup.mem_top _,swaptab (-d) (Or.inr rfl)⟩
  · rintro ⟨⟨ha,A,hA⟩,hp,g,_,hg⟩
    have h := root_shape a ha A hA
    have he := reflection_sum g a b h hg
    rcases h with rfl|rfl
    · left
      refine ⟨rfl,?_⟩
      simp [d,Fin.sum_univ_two] at hp
      funext i
      fin_cases i <;> simp [d] <;> omega
    · right
      refine ⟨rfl,?_⟩
      simp [d,Fin.sum_univ_two] at hp
      funext i
      fin_cases i <;> simp [d] <;> omega

end TSModel

namespace TS
open TSModel

set_option maxHeartbeats 400000 in
theorem modelGL (R : Type) [Field R] [IsAlgClosed R] : (by
  classical
  exact
    let I := Fin 2
    let J := Fin 2
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^2=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    model R ⊤ TS.w TS.D) := by
  classical
  refine ⟨?_,fun g _ => Subgroup.mem_top _,normalGL,?_,?_,?_,rootsGL R⟩
  · intro f h hv
    rcases primeGL f h (fun g => hv g (Subgroup.mem_top _)) with ha|hb
    · exact Or.inl (fun g _ => ha g)
    · exact Or.inr (fun g _ => hb g)
  · intro a
    exact ⟨a,fun j => by simp [TS.w]⟩
  · intro t
    obtain ⟨g,hg⟩ := tor_exists t
    exact ⟨g,Subgroup.mem_top _,hg⟩
  · intro g _ h
    exact central g h

end TS
