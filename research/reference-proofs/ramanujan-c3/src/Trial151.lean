import Transfer151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped InnerProductSpace
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

def Lifts (s : Finset I) (T : I → End ℂ E) (b : E)
    (t : Finset J) (U : J → End ℂ L) (z : L) (good : Set (J → ℂ))
    (target : Set (I → ℂ)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (n : ℕ) (x : Fin n → H) (T' : I → End ℂ H) (U' : J → End ℂ H)
    (v : Fin n → I → ℂ) (w : Fin n → J → ℂ),
    Orthogonal Finset.univ x ∧ EigenOn s Finset.univ x T' v ∧ EigenOn t Finset.univ x U' w ∧
    Nonempty (BatchLift s T b T' (∑ a, x a)) ∧ Nonempty (BatchLift t U z U' (∑ a, x a)) ∧
    ∀ a, x a ≠ 0 → w a ∈ good → ∃ y ∈ target, ∀ i ∈ s, v a i = y i

def Trial (s : Finset I) (c : I → ℂ) (target : Set (I → ℂ)) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
    (J : Type) (t : Finset J) (T : I → End ℂ E) (U : J → End ℂ L)
    (D : Set E) (f : E) (d : J → ℂ) (good : Set (J → ℂ)) (η : ℝ) (z : L),
    (∀ i ∈ s, Continuous (T i)) ∧ f ≠ 0 ∧ (∀ i ∈ s, T i f = c i • f) ∧
    f ∈ closure D ∧ 0 < η ∧ (∀ w, error t w d < η^2 → w ∈ good) ∧
    residual t U d z < (η/3)^2 * ‖z‖^2 ∧
    ∀ b ∈ D, b ≠ 0 → Lifts s T b t U z good target

theorem select_trial {s : Finset I} {c : I → ℂ} {target : Set (I → ℂ)}
    (h : Trial s c target) {ε : ℝ} (hp : 0 < ε) :
    ∃ y ∈ target, error s y c < ε^2 := by
  obtain ⟨E,_,_,L,_,_,J,t,T,U,D,f,d,G,η,z,hc,hf,he,hd,ht,hg,hu,hl⟩ := h
  obtain ⟨b,hb,hn,hk⟩ := truncate s T c hc hf he hd hp
  obtain ⟨H,_,_,n,x,T',U',v,w,ho,hv,hw,⟨p⟩,⟨q⟩,hr⟩ := hl b hb hn
  obtain ⟨a,_,ha,hs,ha'⟩ := lift_block ho hv hw p q hp ht hk hu
  obtain ⟨y,hy,eq⟩ := hr a ha (hg _ ha')
  refine ⟨y,hy,lt_of_eq_of_lt ?_ hs⟩
  exact Finset.sum_congr rfl fun i hi => by rw [eq i hi]

#print axioms select_trial
