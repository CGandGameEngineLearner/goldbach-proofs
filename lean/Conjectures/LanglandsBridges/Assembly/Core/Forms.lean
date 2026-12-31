import Conjectures.LanglandsBridges.Assembly.Core.Radical

open LiuSynthesis LiuAssembly
namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {P : Type}

/-- Data for finite-dimensional central translates of constant terms.
The intended choices include the whole group, with trivial radical. -/
structure Directions (Γ : Subgroup G) (P : Type) where
  D : P → RadicalData Γ
  Z : P → Subgroup G
  m : P → ℕ
  t : ∀ p, Fin (m p) → Z p

namespace Directions
set_option maxHeartbeats 1600000
variable (A : Directions Γ P)
abbrev Coeff (R : Type) := ∀ p, A.Z p → Fin (A.m p) → R

/-- A reduction input independent of all functions. Off the compact part,
a full unipotent orbit over a central translate lies in one double coset.
This version allows noncompact central rays. -/
def Reduces : Prop :=
  ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
    ∃ C : Finset G, ∀ g : G, (∃ c ∈ C, g ∈ DoubleCoset.doubleCoset c Γ L) ∨
      ∃ (p : P) (z : A.Z p), ∃ c ∈ C, ∀ u : (A.D p).N,
        u.val * (z.val * c) ∈ DoubleCoset.doubleCoset g Γ L

variable (w : A.Coeff ℂ)

def recurs (f : G → ℂ) : Prop :=
  ∀ p (z : A.Z p) g, (A.D p).period.term f (z.val * g) =
    ∑ i, w p z i * (A.D p).period.term f ((A.t p i).val * g)

def forms : Submodule ℂ (G → ℂ) where
  carrier := { f | f ∈ locallyConstantQuotient Γ ∧
    (∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ u ∈ L, ∀ g, f (g * u) = f g) ∧ A.recurs w f }
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,⟨⊤,isOpen_univ,fun _ _ _ => rfl⟩,?_⟩
    intro p z g
    simp [Period.term, Period.integrand]
  add_mem' := by
    rintro f h ⟨hf,⟨K,hK,hfK⟩,ef⟩ ⟨hh,⟨L,hL,hhL⟩,eh⟩
    refine ⟨Submodule.add_mem _ hf hh,⟨K ⊓ L,hK.inter hL,?_⟩,?_⟩
    · intro a ha g
      simp only [Pi.add_apply,hfK _ ha.1,hhL _ ha.2]
    intro p z g
    have he (a : G) : (A.D p).period.term (f+h) a =
        (A.D p).period.term f a + (A.D p).period.term h a :=
      map_add ((A.D p).period.termMap a) ⟨f,hf⟩ ⟨h,hh⟩
    simp only [he,ef p z g,eh p z g,mul_add,Finset.sum_add_distrib]
  smul_mem' := by
    rintro b f ⟨hf,⟨K,hK,hfK⟩,ef⟩
    refine ⟨Submodule.smul_mem _ _ hf,⟨K,hK,fun u hu g => congrArg (b • ·) (hfK u hu g)⟩,?_⟩
    intro p z g
    have he (a : G) : (A.D p).period.term (b • f) a = b * (A.D p).period.term f a :=
      map_smul ((A.D p).period.termMap a) b ⟨f,hf⟩
    simp only [he,ef p z g,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem stable (f : G → ℂ) (hf : f ∈ A.forms w) (a : G) :
    (fun g => f (g * a)) ∈ A.forms w := by
  obtain ⟨hf,⟨K,hK,hfK⟩,ef⟩ := hf
  refine ⟨⟨?_,hf.2.comp_continuous (continuous_id.mul continuous_const)⟩,
    ⟨K.comap (MulAut.conj a⁻¹).toMonoidHom,?_,?_⟩,?_⟩
  · intro γ hγ g
    simpa only [mul_assoc] using hf.1 γ hγ (g * a)
  · exact hK.preimage ((continuous_const (y := a⁻¹) |>.mul continuous_id).mul (continuous_const (y := (a⁻¹)⁻¹)))
  · intro u hu g
    have hm : a⁻¹ * u * (a⁻¹)⁻¹ ∈ K := hu
    simpa only [inv_inv,mul_assoc,mul_inv_cancel_left] using hfK _ hm (g*a)
  · intro p z g
    simp only [Period.term_right,mul_assoc]
    exact ef p z (g*a)

def action : Representation ℂ G (A.forms w) where
  toFun a := { toFun := fun f => ⟨fun g => f.val (g * a), A.stable w _ f.property a⟩
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f g
    change f.val (g * 1) = f.val g
    rw [mul_one]
  map_mul' := by
    intro a b
    ext f g
    change f.val (g * (a*b)) = f.val (g*a*b)
    rw [mul_assoc]

theorem determined (L : Subgroup G) (C : Finset G)
    (hC : ∀ g : G, (∃ c ∈ C, g ∈ DoubleCoset.doubleCoset c Γ L) ∨
      ∃ (p : P) (z : A.Z p), ∃ c ∈ C, ∀ u : (A.D p).N,
        u.val * (z.val * c) ∈ DoubleCoset.doubleCoset g Γ L)
    (f : A.forms w) (hL : ∀ u ∈ L, A.action w u f = f)
    (v : ∀ c ∈ C, f.val c = 0)
    (b : ∀ p i, ∀ c ∈ C, (A.D p).period.term f.val ((A.t p i).val * c) = 0) :
    f = 0 := by
  have eq (x y : G) (h : x ∈ DoubleCoset.doubleCoset y Γ L) : f.val x = f.val y := by
    obtain ⟨γ,hγ,u,hu,hx⟩ := DoubleCoset.mem_doubleCoset.mp h
    rw [hx]
    exact (congrArg (fun a : A.forms w => a.val (γ*y)) (hL u hu)).trans (f.property.1.1 _ hγ _)
  apply Subtype.ext
  funext g
  change f.val g = 0
  rcases hC g with ⟨c,hc,hg⟩ | ⟨p,z,c,hc,hg⟩
  · exact (eq g c hg).trans (v c hc)
  have hi : (A.D p).period.integrand f.val (z.val*c) =
      (A.D p).period.integrand (fun _ => f.val g) (z.val*c) := by
    funext x
    exact eq _ _ (hg x.out⁻¹)
  have e := f.property.2.2 p z c
  have hv : (A.D p).period.term f.val (z.val*c) = f.val g := by
    rw [Period.term,hi]
    exact (A.D p).period.term_constant _ _
  rw [← hv,e]
  exact Finset.sum_eq_zero fun i _ => by rw [b p i c hc,mul_zero]

/-- Each individual constant term has a finite-dimensional central orbit. -/
theorem finiteExponent (f : A.forms w) (p : P) :
    ∃ B : Submodule ℂ (G → ℂ), FiniteDimensional ℂ B ∧
      ∀ z : A.Z p, (fun g => (A.D p).period.term f.val (z.val*g)) ∈ B := by
  let b (i : Fin (A.m p)) (g : G) := (A.D p).period.term f.val ((A.t p i).val*g)
  refine ⟨Submodule.span ℂ (Set.range b),FiniteDimensional.span_of_finite ℂ (Set.finite_range b),?_⟩
  intro z
  have e : (fun g => (A.D p).period.term f.val (z.val*g)) =
      ∑ i, w p z i • b i := by
    funext g
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b]
    exact f.property.2.2 p z g
  rw [e]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

/-- Admissibility by finite point values and finite boundary evaluations.
No compact-support condition is imposed on the functions. -/
theorem admissible [Fintype P] (hr : A.Reduces) : Occurs (A.action w) (A.action w) := by
  let V := A.forms w
  let ρ := A.action w
  refine ⟨⟨⊤,fun _ _ _ => Submodule.mem_top, (⊤ : Submodule ℂ V).subtype,
    fun v => ⟨⟨v,Submodule.mem_top⟩,rfl⟩,fun _ _ _ h => h⟩,?_,?_⟩
  · intro f
    obtain ⟨K,hK,hf⟩ := f.property.2.1
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    refine ⟨(fun b => a⁻¹*b) ⁻¹' (K : Set G),hK.preimage (continuous_const.mul continuous_id),
      show a⁻¹*a ∈ K by simp,?_⟩
    intro b hb
    apply Subtype.ext
    funext g
    change f.val (g*b) = f.val (g*a)
    simpa only [mul_assoc,mul_inv_cancel_left] using hf _ hb (g*a)
  intro L ho hc
  let W : Submodule ℂ V :=
    { carrier := {v | ∀ a ∈ L, ρ a v = v}
      zero_mem' := fun a _ => map_zero (ρ a)
      add_mem' := fun {x y} hx hy a ha => by rw [map_add,hx a ha,hy a ha]
      smul_mem' := fun c x hx a ha => by rw [map_smul,hx a ha] }
  refine ⟨W,?_,fun _ => Iff.rfl⟩
  obtain ⟨C,hC⟩ := hr L ho hc
  let X := C → ℂ
  let Y := (Σ p, Fin (A.m p)) → C → ℂ
  let val : W →ₗ[ℂ] X :=
    { toFun := fun f c => f.val.val c.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let sub : W →ₗ[ℂ] locallyConstantQuotient Γ :=
    { toFun := fun f => ⟨f.val.val,f.val.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bdry : W →ₗ[ℂ] Y := LinearMap.pi (fun pi => LinearMap.pi (fun c =>
    ((A.D pi.1).period.termMap ((A.t pi.1 pi.2).val*c.val)).comp sub))
  have : FiniteDimensional ℂ (X × Y) := by unfold X Y; infer_instance
  refine FiniteDimensional.of_injective (val.prod bdry) ?_
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have h1 : val x = 0 := congrArg Prod.fst hx
  have h2 : bdry x = 0 := congrArg Prod.snd hx
  exact Subtype.ext (A.determined w L C hC x.val x.property
    (fun c hc => congrFun h1 ⟨c,hc⟩) (fun p i c hc => congrFun (congrFun h2 ⟨p,i⟩) ⟨c,hc⟩))

end Directions
end
end LiuEisenstein
#print axioms LiuEisenstein.Directions.finiteExponent
#print axioms LiuEisenstein.Directions.admissible
