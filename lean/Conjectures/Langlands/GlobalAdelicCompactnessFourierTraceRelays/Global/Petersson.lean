import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Pairing
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CenterQuotient

namespace LanglandsBCKit.GlobalInterfaces

/-! Petersson pairing on the quotient by the center and the rational
subgroup. The two functions may have nontrivial central characters.
Only the product is required to descend. -/

noncomputable section
namespace LanglandsBCGlobal.Pole

open MeasureTheory Automorphic Centered
variable {G V U : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G U}

def Realization (ρ : Representation ℂ G V) :=
  {a : V →ₗ[ℂ] (G → ℂ) // ∀ g v x, a (ρ g v) x = a v (x * g)}

abbrev Realization.coeff (A : Realization ρ) : V →ₗ[ℂ] (G → ℂ) := A.1

theorem Realization.action (A : Realization ρ) (g : G) (v : V) (x : G) :
    A.coeff (ρ g v) x = A.coeff v (x * g) := A.2 g v x

variable [MeasurableSpace (Adj G)] {Γ : Subgroup G}
  {s : Automorphic.Section (image Γ)} {ν : Measure (Adj G)}
  {A : Realization ρ} {B : Realization σ}

structure Petersson (s : Automorphic.Section (image Γ)) (ν : Measure (Adj G))
    (A : Realization ρ) (B : Realization σ) : Prop where
  balance : ∀ v w (z : Subgroup.center G) γ, γ ∈ Γ → ∀ g,
    A.coeff v (z.val * (γ * g)) * B.coeff w (z.val * (γ * g)) = A.coeff v g * B.coeff w g
  finite : ∀ v w, Integrable (fun x => A.coeff v (representative s x) *
    B.coeff w (representative s x)) (s.volume ν)

namespace Petersson

variable (h : Petersson s ν A B)

def integral (h : Petersson s ν A B) : V →ₗ[ℂ] U →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := fun w => ∫ x, A.coeff v (representative s x) *
        B.coeff w (representative s x) ∂s.volume ν
      map_add' := fun w u => by
        simp only [map_add, Pi.add_apply, mul_add]
        exact integral_add (h.finite v w) (h.finite v u)
      map_smul' := fun c w => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm (A.coeff v _), integral_const_mul] }
  map_add' := by
    intro v u
    apply LinearMap.ext
    intro w
    simp only [map_add, Pi.add_apply, add_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]
    exact integral_add (h.finite v w) (h.finite u w)
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro w
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, mul_assoc, integral_const_mul]

include h in
theorem change (v : V) (w : U) (g : G) :
    A.coeff v g * B.coeff w g = A.coeff v (representative s (point Γ g)) *
      B.coeff w (representative s (point Γ g)) := by
  obtain ⟨z,γ,hγ,e⟩ := representativeDomain s g
  exact (congrArg (fun x => A.coeff v x * B.coeff w x) e).trans (h.balance v w z γ hγ _)

theorem positive (v : V) (w : U)
    (dual : ∀ g, B.coeff w g = (starRingEnd ℂ) (A.coeff v g))
    (live : ¬ (fun x => A.coeff v (representative s x)) =ᵐ[s.volume ν] 0) :
    0 < (h.integral v w).re := by
  let f := fun x => A.coeff v (representative s x) * B.coeff w (representative s x)
  have hf : Integrable f (s.volume ν) := h.finite v w
  have eq (x) : RCLike.re (f x) = Complex.normSq (A.coeff v (representative s x)) := by
    dsimp only [f]
    rw [dual, Complex.mul_conj]
    exact Complex.ofReal_re _
  have ha : 0 ≤ (fun x => RCLike.re (f x)) := fun x =>
    (Complex.normSq_nonneg _).trans_eq (eq x).symm
  change 0 < RCLike.re (∫ x, f x ∂s.volume ν)
  rw [← integral_re hf]
  refine lt_of_le_of_ne (integral_nonneg ha) (Ne.symm ?_)
  intro e
  have he := (integral_eq_zero_iff_of_nonneg ha hf.re).mp e
  apply live
  filter_upwards [he] with x hx
  exact Complex.normSq_eq_zero.mp ((eq x).symm.trans hx)

theorem positiveAt [TopologicalSpace G] [IsTopologicalGroup G]
    [(s.volume ν).IsOpenPosMeasure] (v : V) (w : U)
    (dual : ∀ g, B.coeff w g = (starRingEnd ℂ) (A.coeff v g))
    (hc : Continuous (A.coeff v)) (hn : ∃ g, A.coeff v g ≠ 0) :
    0 < (h.integral v w).re := by
  apply h.positive v w dual
  intro he
  have opn : IsOpenMap (point Γ) :=
    QuotientGroup.isOpenMap_coe.comp
      (MulOpposite.opHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe)
  let S := {g | A.coeff v g ≠ 0}
  have hs : IsOpen S := isOpen_ne_fun hc continuous_const
  have pos := (opn S hs).measure_pos (s.volume ν) (Set.Nonempty.image _ hn)
  apply pos.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [he] with x hx
  rintro ⟨g,hg,rfl⟩
  have e := h.change v w g
  change A.coeff v (representative s (point Γ g)) = 0 at hx
  rw [hx, zero_mul, dual] at e
  exact mul_ne_zero hg ((map_ne_zero (starRingEnd ℂ)).mpr hg) e

theorem invariantOf (preserves : ∀ g : G, MeasurePreserving
    (fun x : Space Γ => MulOpposite.op (quotient g) • x) (s.volume ν) (s.volume ν))
    (g : G) (v : V) (w : U) :
    h.integral (ρ g v) (σ g w) = h.integral v w := by
  let f := fun x => A.coeff v (representative s x) * B.coeff w (representative s x)
  have hm := preserves g
  have hi : AEStronglyMeasurable f (s.volume ν) := (h.finite v w).1
  have e : ∀ x, A.coeff (ρ g v) (representative s x) * B.coeff (σ g w) (representative s x) =
      f (MulOpposite.op (quotient g) • x) := by
    intro x
    rw [A.action, B.action, h.change]
    have he : point Γ (representative s x * g) = MulOpposite.op (quotient g) • x := by
      rw [point, map_mul, projectRight, repQuotient, s.proj]
    rw [he]
  change (∫ x, A.coeff (ρ g v) (representative s x) * B.coeff (σ g w) (representative s x)
    ∂s.volume ν) = ∫ x, f x ∂s.volume ν
  simp only [e]
  have hi' : AEStronglyMeasurable f
      (Measure.map (fun x => MulOpposite.op (quotient g) • x) (s.volume ν)) := by
    rw [show Measure.map _ (s.volume ν) = s.volume ν from hm.map_eq]
    exact hi
  exact (integral_map hm.measurable.aemeasurable hi').symm.trans
    (congrArg (fun m => ∫ x, f x ∂m) hm.map_eq)

variable [MeasurableMul (Adj G)] [Countable (image Γ)]
  [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

theorem invariant (g : G) (v : V) (w : U) :
    h.integral (ρ g v) (σ g w) = h.integral v w :=
  h.invariantOf (fun a => rightInvariant (s.fundamental ν) (quotient a)) g v w

def pairing (h : Petersson s ν A B) : Pair ρ σ := ⟨h.integral, h.invariant⟩

end Petersson
end LanglandsBCGlobal.Pole
end

end LanglandsBCKit.GlobalInterfaces
