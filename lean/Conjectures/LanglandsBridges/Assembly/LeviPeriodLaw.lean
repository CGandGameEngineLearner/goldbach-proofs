import Conjectures.LanglandsBridges.Assembly.OrbitDifferences
import Conjectures.LanglandsBridges.Assembly.FullTermLaw
namespace V1Assembly
open LiuAssembly LiuSynthesis
set_option maxHeartbeats 3600000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def LeviPeriodLaw (Γ J : Subgroup G) (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    (f : G → ℂ) (c : S → ℂ) : Prop := by
  classical
  exact ∀ (d : RadicalData Γ) (ho : IsOpen (J : Set G)),
    let C := d.period.term f
    ∀ M : Subgroup G, M ≤ Γ → M ≤ Subgroup.normalizer (d.N : Set G) →
    let H := d.N ⊔ M
    let Y := DoubleCoset.Quotient (H : Set G) (J : Set G)
    let cl := DoubleCoset.mk H J
    (∀ a ∈ H, ∀ x, C (a*x) = C x) ∧
    (∀ a ∈ H, ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ x, d.period.term y (a*x) = d.period.term y x) ∧
    d.average J ho f = C ∧
    (∀ x, C (cl x).out = C x) ∧
    (∀ j x, (∑ l, C (x * gs j l)) = c j * C x) ∧
    ∀ (R T W : Type) [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial S ℂ) R]
      [IsScalarTower ℂ (MvPolynomial S ℂ) R]
      [CommRing T] [Algebra (MvPolynomial S ℂ) T] [Group W] [Finite W] [MulSemiringAction W T]
      [SMulCommClass W (MvPolynomial S ℂ) T] [Algebra.IsInvariant (MvPolynomial S ℂ) T W]
      (inc : R →ₐ[MvPolynomial S ℂ] T) (_ : Function.Injective inc)
      (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) (r : ℕ) (L : Multiplicative (Fin r → ℤ) →* R)
      (δ : Multiplicative (Fin r → ℤ) →* ℝ) (_ : ∀ a, 0 < δ a)
      (z : Multiplicative (Fin r → ℤ) →* G),
    (∀ a F x, ρ (L a) F (cl x) = F (cl (z a*x))) →
    (∀ j F x, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) F (cl x) =
      ∑ l, F (cl (x * gs j l))) →
    (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ a, (fun x => C (z a * x)) ∈ D) ∧
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ z (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (d.period.term y) = 0

theorem leviPeriodLaw (Γ J : Subgroup G) (ho : IsOpen (J : Set G))
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G)
    (f : G → ℂ) (c : S → ℂ)
    (hf : (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, rightTranslate G j f = f)
    (eig : ∀ j, (∑ l, rightTranslate G (gs j l) f) = c j • f) :
    LeviPeriodLaw Γ J S ns gs f c := by
  classical
  unfold LeviPeriodLaw
  intro d hJ C M hm hn H Y cl
  have fix (j) (hj : j ∈ J) (g : G) : f (g*j) = f g := congrFun (hf.2 j hj) g
  have mem : f ∈ locallyConstantQuotient Γ := by
    refine ⟨hf.1,(IsLocallyConstant.iff_exists_open _).mpr fun x => ?_⟩
    refine ⟨(fun y => x⁻¹*y) ⁻¹' (J : Set G), ho.preimage (continuous_const.mul continuous_id),
      show x⁻¹*x ∈ J by simp,fun y hy => ?_⟩
    simpa only [mul_inv_cancel_left] using fix _ hy x
  let P : Subgroup G := {
    carrier := {a | ∀ x, C (a*x) = C x}
    one_mem' := by intro x; simp
    mul_mem' := by intro a b ha hb x; rw [mul_assoc,ha,hb]
    inv_mem' := by
      intro a ha x
      exact ((congrArg C (mul_inv_cancel_left a x)).symm.trans (ha (a⁻¹*x))).symm }
  have incl : H ≤ P := sup_le
    (fun n h x => d.period.term_left f mem x ⟨n,h⟩)
    (fun m h x => rationalPeriod d f mem J ho fix m (hm h) (hn h) x)
  have down (x : G) : C (cl x).out = C x := by
    obtain ⟨n,hn,j,hj,he⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (cl x)).symm
    rw [he]
    unfold C
    rw [← d.period.term_right,show (fun g => f (g*j)) = f from funext (fix j hj)]
    exact incl hn x
  have eigen (j : S) (x : G) : (∑ l, C (x * gs j l)) = c j * C x := by
    let H := ∑ l, rightTranslate G (gs j l)
    have hH (u : G → ℂ) (a : G) : H u a = ∑ l, u (a * gs j l) := by
      unfold H
      rw [LinearMap.sum_apply,Finset.sum_apply]
      rfl
    exact (hH C x).symm.trans (congrFun (d.period.term_eigen H (c j) (gs j) hH f mem (by unfold H; rw [LinearMap.sum_apply,eig])) x)
  have invariance (a : G) (ha : a ∈ H) (y : G → ℂ)
      (hy : y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f)) (x : G) :
      d.period.term y (a*x) = d.period.term y x := by
    let T : Module.End ℂ (G → ℂ) := {
      toFun := fun v g => v (a*g) - v g
      map_add' := by intro u v; ext g; simp; ring
      map_smul' := by intro t v; ext g; simp [mul_sub] }
    have comm (b : G) (v : G → ℂ) : rightTranslate G b (T v) = T (rightTranslate G b v) := by
      funext w
      change v (a*(w*b)) - v (w*b) = v (a*w*b) - v (w*b)
      rw [mul_assoc]
    have hz : T (d.period.term f) = 0 := funext fun g => sub_eq_zero.mpr (incl ha g)
    exact sub_eq_zero.mp (congrFun (orbitKernel d.period f mem T comm hz y hy) x)
  refine ⟨fun _ ha => incl ha,invariance,d.average_eq J hJ f mem fix,down,eigen,?_⟩
  intro R T W _ _ _ _ _ _ _ _ _ _ _ inc hi ρ r L δ pos z ht hh
  let g : Y → ℂ := fun y => C y.out
  have he (j : S) : ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) g = c j • g := by
    funext y
    have h := hh j g y.out
    rw [show cl y.out = y from DoubleCoset.out_eq' y] at h
    rw [h]
    simp only [g,down,Pi.smul_apply,smul_eq_mul,eigen]
  have e := normalizedExponents (W:=W) inc hi ρ L δ pos z cl ht g c he
  rw [show g ∘ cl = C from funext down] at e
  obtain ⟨D,hD,hd⟩ := finiteLeftOrbit (W:=W) inc hi ρ L z cl ht g c he
  obtain ⟨b,χ,hχ⟩ := e
  refine ⟨⟨D,hD,fun a => ?_⟩,b,χ,fun y hy a =>
    orbitDifferences d.period f mem δ z χ a (hχ a) y hy⟩
  simpa only [g,down] using hd a
#print axioms leviPeriodLaw
end V1Assembly
