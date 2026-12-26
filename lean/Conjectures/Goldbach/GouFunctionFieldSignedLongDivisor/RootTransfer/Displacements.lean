import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.AffineLift
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.MobiusLimit

/-!
# Polynomial families in displacement coordinates

Parameters are kept as functions. The displacement variables are genuine
polynomial variables. This permits the same formulas to be used for
coefficient estimates and for evaluation on each finite orbit.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Dwork TgfqtShortProof Finset MvPolynomial Filter

namespace RootTransfer

variable {p d n s : ℕ} [Fact p.Prime] {J : Type}

abbrev Sheet (J : Type) (p n : ℕ) [Fact p.Prime] := (J → ℂ_[p]) → Pol (Fin n) p

def ground (J : Type) (n : ℕ) : ℂ_[p] →+* Sheet J p n :=
  (Pi.constRingHom (J → ℂ_[p]) _).comp C

theorem ground_inj : Function.Injective (ground (p:=p) J n) := by
  intro a b h
  exact C_injective (Fin n) _ (congrFun h 0)

def specialize (z : J → ℂ_[p]) (x : Fin n → ℂ_[p]) : Sheet J p n →+* ℂ_[p] :=
  (eval x).comp (Pi.evalRingHom (fun _ => Pol (Fin n) p) z)

@[simp] theorem specialize_ground (z : J → ℂ_[p]) (x : Fin n → ℂ_[p]) (a : ℂ_[p]) :
    specialize z x (ground J n a) = a := eval_C a

def input (D : Data p) (A : Family p d J n) (b : ZMod d) (i : Fin n) : Sheet J p n :=
  fun z => C (affine A b z i) + C D.π * X i

def baseNext (A : Family p d J n) (b : ZMod d) (i : Fin n) : Sheet J p n :=
  fun z => C (affine A (b+1) (fun j => z j ^ p) i)

def evolve (D : Data p) (A : Family p d J n) (b : ZMod d) (i : Fin n) : Sheet J p n :=
  ground J n D.π⁻¹ * (phi p (ground J n D.z) (input D A b) i - baseNext A b i)

def Hstep (D : Data p) (A : Family p d J n) (b : ZMod d) (z : J → ℂ_[p])
    (i : Fin n) : Pol (Fin n) p := evolve D A b i z

def Wstep (D : Data p) (A : Family p d J n) (b : ZMod d) (z : J → ℂ_[p]) : Weights p n :=
  fun _ => Matrix.of fun u v => wideDet p (input D A b) u v z

def Tstep (D : Data p) (A : Family p d J n) (N k : ℕ) (b : ZMod d) (z : J → ℂ_[p]) :=
  block N (Hstep D A b z) (Wstep D A b z k)

def alongH (D : Data p) (A : Family p d J n) (t : J → FExt p d s) (b : ℕ) :=
  Hstep D A b (coords t b)

def alongW (D : Data p) (A : Family p d J n) (t : J → FExt p d s) (b : ℕ) :=
  Wstep D A b (coords t b)

def location (D : Data p) (A : Family p d J n) (t : J → FExt p d s)
    (v : Fin n → ℂ_[p]) (b : ℕ) (i : Fin n) :=
  D.π⁻¹ * (coeffPoint (raised v (p^b)) i - affine A b (coords t b) i)

variable (D : Data p) (A : Family p d J n) (t : J → FExt p d s)

theorem specialize_input (b : ZMod d) (i : Fin n) (z : J → ℂ_[p]) (x : Fin n → ℂ_[p]) :
    specialize z x (input D A b i) = affine A b z i + D.π * x i := by
  rw [specialize,RingHom.comp_apply,Pi.evalRingHom_apply,input,map_add,map_mul,eval_C,eval_C,eval_X]

theorem eval_along (b : ℕ) (x : Fin n → ℂ_[p]) (i : Fin n) :
    D.π * eval x (alongH D A t b i) =
      phi p D.z (fun j => affine A b (coords t b) j + D.π * x j) i -
        affine A (b+1:ℕ) (coords t (b+1)) i := by
  change D.π * specialize (coords t b) x (evolve D A b i) = _
  rw [evolve,map_mul,specialize_ground,mul_inv_cancel_left₀ D.ne,map_sub,map_phi,
    specialize_ground]
  have he : specialize (coords t b) x (baseNext A b i) =
      affine A (b+1:ℕ) (coords t (b+1)) i := by
    change eval x (C (affine A ((b:ZMod d)+1) (fun j => coords t b j ^ p) i)) = _
    rw [eval_C,coords_next,Nat.cast_add,Nat.cast_one]
  rw [he]
  exact congrArg (fun g => phi p D.z g i - _) (funext (fun j => specialize_input D A _ j _ _))

theorem at_location (v : Fin n → ℂ_[p]) (b : ℕ) (i : Fin n) :
    affine A b (coords t b) i + D.π * location D A t v b i = coeffPoint (raised v (p^b)) i := by
  rw [location,mul_inv_cancel_left₀ D.ne,add_sub_cancel]

theorem eval_weights (hn : 0 < n) (v : Fin n → ℂ_[p]) (b k : ℕ) :
    (alongW D A t b k).map (eval (location D A t v b)) =
      step n k (rootPoly (raised v (p^b))) p := by
  ext u w
  change specialize (coords t b) (location D A t v b) (wideDet p (input D A b) u w) = _
  have he : specialize (coords t b) (location D A t v b) ∘ input D A b =
      coeffPoint (raised v (p^b)) := by
    funext i
    rw [Function.comp_apply,specialize_input,at_location]
  rw [map_wideDet,he,← step_wideDet hn (Fact.out : p.Prime).one_lt,coeffPoint,
    monicPoly_vecOf (rootPoly_deg _)]

theorem mul_location (v : Fin n → ℂ_[p]) (b : ℕ) (i : Fin n) :
    D.π * location D A t v b i = coeffPoint (raised v (p^b)) i - affine A b (coords t b) i := by
  rw [location,mul_inv_cancel_left₀ D.ne]

theorem at_location_rep (v : Fin n → ℂ_[p]) (b : ℕ) :
    represents p D.z D.π (raised v (p^b))
      (centre (location D A t v b) (location D A t v (b+1)) (alongH D A t b)) := by
  intro w i
  rw [centre,map_sub,eval_C,move,eval_subst,mul_sub,eval_along]
  have he (j : Fin n) :
      affine A b (coords t b) j + D.π * eval w (drift (location D A t v b) j) =
        coeffPoint (raised v (p^b)) j + D.π * w j := by
    rw [drift,map_add,eval_C,eval_X,mul_add,← add_assoc,at_location]
  simp_rw [he]
  rw [mul_location D A t v (b+1),pow_succ p b,raised_mul]
  abel

theorem trajectory (ho : p ≠ 2) (v : Fin n → ℂ_[p]) (b : ℕ) (i : Fin n) :
    eval (location D A t v b) (alongH D A t b i) = location D A t v (b+1) i := by
  apply mul_left_cancel₀ D.ne
  rw [eval_along,mul_location D A t v (b+1)]
  simp_rw [at_location]
  rw [coeffPoint,phi_roots D.hz ho,pow_succ p b,raised_mul]
  rfl

theorem location_cycle (hd : 1 ≤ d) (hs : 1 ≤ s) {v : Fin n → ℂ_[p]}
    {τ : Equiv.Perm (Fin n)} (hτ : ∀ i, v (τ i) = v i ^ (p^(d*s))) :
    location D A t v (d*s) = location D A t v 0 := by
  have he : ((d*s:ℕ) : ZMod d) = 0 := by rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]
  funext i
  rw [location,location,coords_cycle hd hs,he,Nat.cast_zero,pow_zero,raised_one,
    coeffPoint,show rootPoly (raised v (p^(d*s))) = _ from rootPoly_fix hτ]
  rfl

theorem location_small (hd : 1 ≤ d) (hs : 1 ≤ s) {f : Polynomial (FExt p d s)}
    (h : A.realizes hd hs t f) {v : Fin n → Geom p}
    (hv : f.map (embed p d s) = rootPoly v) (b : ℕ) (i : Fin n) :
    orderBound (location D A t (liftList v) b i) 0 :=
  (D.inverse.mul (affine_error hd hs h hv b i)).mono (by norm_num)

def approx (D : Data p) (A : Family p d J n) (N : ℕ) {s : ℕ} (t : J → FExt p d s) :=
  traceSum N (d*s) (alongH D A t) (alongW D A t)

theorem approx_limit (ho : p ≠ 2) (hd : 1 ≤ d) (hs : 1 ≤ s) (hn : 0 < n)
    {f : Polynomial (FExt p d s)} (hf : f.IsMonicOfDegree n) (h : A.realizes hd hs t f)
    (hh : ∀ b a, level (alongH D A t b a) (1/2))
    (hw : ∀ b k i j, level (alongW D A t b k i j) 0) :
    Tendsto (fun N => approx D A N t) atTop (𝓝 (GFGStep.muZ f : ℂ_[p])) := by
  obtain ⟨v,τ,hv,hτ⟩ := frob_roots hd hs hf
  rw [← mobius_value hd hs hv hτ hf]
  exact sign_trace_limit ho D.ne D.hz (Nat.mul_pos hd hs) (lift_perm hτ)
    (location_small D A t hd hs h hv) (location_cycle D A t hd hs (lift_perm hτ))
    (trajectory D A t ho (liftList v)) hh hw (at_location_rep D A t _) (eval_weights D A t hn _)

end RootTransfer
