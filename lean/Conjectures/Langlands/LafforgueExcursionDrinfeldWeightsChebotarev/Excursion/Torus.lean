
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Parameter


noncomputable section
namespace LFInfra.Excursion

namespace Torus
variable {K Γ : Type*} [Field K] [Group Γ] {r : ℕ} {I J : Type}

abbrev T (K : Type*) [Field K] (r : ℕ) := Fin r → Kˣ

def weight (a : Fin r) (b : Bool) : T K r →* Kˣ where
  toFun t := if b then (t a)⁻¹ else t a
  map_one' := by simp
  map_mul' x y := by cases b <;> simp [mul_comm]

def letter (i : I) (a : Fin r) (b : Bool) (z : I → T K r) : K :=
  weight a b (z i)

def generators (K : Type*) [Field K] (r : ℕ) (I : Type) : Set ((I → T K r) → K) :=
  {f | ∃ i a b, f = letter i a b}

/-- Laurent polynomial functions on the split torus. -/
def laurent (K : Type*) [Field K] (r : ℕ) (I : Type) := Algebra.adjoin K (generators K r I)

private lemma regular_word (w : List J) (a : Fin r) (b : Bool) :
    (fun z : J → T K r => (weight a b (w.map z).prod : K)) ∈ laurent K r J := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, Units.val_one]; exact (laurent K r J).one_mem
  | cons j w ih =>
    have h : letter j a b ∈ laurent K r J := Algebra.subset_adjoin ⟨j,a,b,rfl⟩
    simpa only [List.map_cons, List.prod_cons, map_mul, Units.val_mul] using!
      (laurent K r J).mul_mem h ih

def coordinates (K : Type*) [Field K] (r : ℕ) : Coordinate K (T K r) where
  ring I := laurent K r I
  invariant f x g := by simp [mul_comm g]
  regular := by
    intro I J _ _ w f
    obtain ⟨f,hf⟩ := f
    change f ∘ words w ∈ laurent K r J
    unfold laurent at hf
    induction hf using Algebra.adjoin_induction with
    | mem f h =>
      obtain ⟨i,a,b,rfl⟩ := h
      exact regular_word (w i) a b
    | algebraMap c => exact (laurent K r J).algebraMap_mem c
    | add _ _ _ _ h g => exact (laurent K r J).add_mem h g
    | mul _ _ _ _ h g => exact (laurent K r J).mul_mem h g

def ratio (i : I) (a : Fin r) (b : Bool) :
    (Option I → T K r) →* K where
  toFun z := weight a b (z (some i) * (z none)⁻¹)
  map_one' := by simp
  map_mul' x y := by
    simp only [Pi.mul_apply, mul_inv]
    rw [show x (some i) * y (some i) * ((x none)⁻¹ * (y none)⁻¹) =
        x (some i) * (x none)⁻¹ * (y (some i) * (y none)⁻¹) by ac_rfl, map_mul, Units.val_mul]

def monomial (i : I) (a : Fin r) (b : Bool) : Coefficient K (T K r) I where
  W := ModuleCat.of K K
  finite := inferInstanceAs (Module.Finite K K)
  dual := (algebraMap K (Module.End K K)).toMonoidHom.comp (ratio i a b)
  x := (1 : K)
  ξ := LinearMap.id
  fixed g := by
    change ratio i a b (fun _ => g) * (1 : K) = 1
    simp [ratio]
  cofixed g v := by
    change ratio i a b (fun _ => g) * (v : K) = v
    simp [ratio]

theorem covered : Covered (coordinates K r) := by
  intro I _ f
  obtain ⟨f,hf⟩ := f
  change f ∈ Algebra.adjoin K (generators K r I) at hf
  change ∃ c : Coefficient K (T K r) I, c.value = f
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,a,b,rfl⟩ := h
    refine ⟨monomial i a b, ?_⟩
    funext z
    change ratio i a b (anchor z) * (1 : K) = _
    simp [ratio, anchor, letter]
  | algebraMap c => exact ⟨Coefficient.scalar c,rfl⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨a.plus b, rfl⟩
  | mul _ _ _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨a.tensor b, funext (a.value_tensor b)⟩

abbrev Character (K Γ : Type*) [Field K] [Group Γ] (r : ℕ) :=
  Pseudo (coordinates K r) Γ

variable [Finite I] (P : Character K Γ r)
def X (K : Type*) [Field K] (i : I) (a : Fin r) (b : Bool) : (coordinates K r).ring I :=
  ⟨letter i a b, Algebra.subset_adjoin ⟨i,a,b,rfl⟩⟩

def val (g : Γ) (a : Fin r) (b : Bool) :=
  P.atTuple (fun _ : Unit => g) (X K () a b)

lemma inverse (g : Γ) (a : Fin r) : val P g a false * val P g a true = 1 := by
  unfold val
  rw [← map_mul]
  have e : X K () a false * X K () a true = 1 := by
    apply Subtype.ext
    funext z
    change (z () a).val * ((z () a)⁻¹).val = 1
    rw [← Units.val_mul, mul_inv_cancel]; rfl
  rw [e, map_one]

lemma atLeg (z : I → Γ) (i : I) (a : Fin r) (b : Bool) :
    P.atTuple z (X K i a b) = val P (z i) a b := by
  have e : X K i a b = (coordinates K r).reindex (fun _ : Unit => i) (X K () a b) := by
    apply Subtype.ext
    funext x
    rw [Coordinate.reindex_apply]
    rfl
  rw [e, P.merge]
  rfl

lemma val_mul (g h : Γ) (a : Fin r) :
    val P (g*h) a false = val P g a false * val P h a false := by
  let w : Unit → List Bool := fun _ => [false, true]
  let z : Bool → Γ := fun b => if b then h else g
  have e : (coordinates K r).pull w (X K () a false) =
      X K false a false * X K true a false := by
    apply Subtype.ext
    funext t
    change (words w t () a).val = (t false a).val * (t true a).val
    simp [words,w]
  have H := P.natural w z (X K () a false)
  rw [e, map_mul, atLeg, atLeg, atLeg] at H
  simpa [words,w,z] using H.symm

def rho : Γ →* T K r where
  toFun g a := ⟨val P g a false, val P g a true, inverse P g a,
    (mul_comm _ _).trans (inverse P g a)⟩
  map_one' := by
    funext a
    apply Units.ext
    change val P 1 a false = 1
    have e : (coordinates K r).pull (fun _ : Unit => ([] : List Unit)) (X K () a false) = 1 := by
      apply Subtype.ext
      funext z
      change (words (fun _ : Unit => ([] : List Unit)) z () a).val = 1
      simp [words]
    have H := P.natural (fun _ : Unit => ([] : List Unit)) 1 (X K () a false)
    rw [e, map_one, atLeg] at H
    simpa [words] using H.symm
  map_mul' g h := funext fun a => Units.ext (val_mul P g h a)

theorem ext_one (Q : Character K Γ r) (h : ∀ g a b, val P g a b = val Q g a b) : P = Q := by
  apply Pseudo.ext
  funext I _ z
  apply AlgHom.adjoin_ext (s := generators K r I)
  intro f hf
  obtain ⟨i,a,b,rfl⟩ := hf
  change P.atTuple z (X K i a b) = Q.atTuple z (X K i a b)
  rw [atLeg, atLeg, h]

/-- Characters of the scalar excursion system are classified by the unit coordinates. -/
def equivalence : Character K Γ r ≃ (Γ →* T K r) where
  toFun := rho
  invFun := Pseudo.parameter (coordinates K r)
  left_inv P := by
    apply ext_one
    intro g a b
    cases b <;> rfl
  right_inv ρ := by
    apply MonoidHom.ext
    intro g
    funext a
    exact Units.ext rfl

theorem determined (Q : Character K Γ r) (h : P.theta Unit = Q.theta Unit) : P = Q :=
  ext_one P Q fun g a b => congrArg (fun F => F (X K () a b) (fun _ => g)) h

theorem realized (P : Character K Γ r) :
    ∃ (E : ExcursionSystem (coordinates K r) Γ K) (ν : E.algebra →ₐ[K] K), E.extract ν = P := by
  let E := ExcursionSystem.ofParameter K (rho P) covered
  exact ⟨E, ExcursionSystem.atOne.comp E.algebra.val,
    (ExcursionSystem.extract_parameter (rho P) covered).trans (equivalence.left_inv P)⟩

end Torus
end LFInfra.Excursion
