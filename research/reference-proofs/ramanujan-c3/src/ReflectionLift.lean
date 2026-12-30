import WeylReflection
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {m r : ℕ} {J L : Subgroup (GLPoints m K)}

def RankOne : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (A : Subgroup (GLPoints n k)), GeomReductive A → ∀ (T : TorusChart d A) (a : Weight d),
    Positive T A a → ∃ w ∈ A, ∃ f : SplitPoints d k → SplitPoints d k,
      (∀ t, w * T.t t * w⁻¹ = T.t (f t)) ∧ (∀ t, wtEval a (f t) = (wtEval a t)⁻¹) ∧
      (∀ t, wtEval a t = 1 → f t = t)

def restrictChart (T : TorusChart r J) (h : L ≤ J) (ht : T.t.range ≤ L) :
    TorusChart r L where
  t := T.t
  inside := ht
  regular := T.regular
  inverse := T.inverse
  injective := T.injective
  maximal := fun g hg => T.maximal g (h hg)

theorem same_action (T : TorusChart r J) (h : L ≤ J) (ht : T.t.range ≤ L)
    (g : GLPoints m K) (hg : g ∈ J) (w : GLPoints m K) (hw : w ∈ L)
    (he : ∀ t, g * T.t t * g⁻¹ = w * T.t t * w⁻¹) : g ∈ L := by
  have hx : w⁻¹ * g ∈ T.t.range := by
    apply T.maximal _ (J.mul_mem (J.inv_mem (h hw)) hg)
    intro t
    have eq := congrArg (fun y => w⁻¹ * y * g) (he t)
    simpa only [← mul_assoc,inv_mul_cancel,inv_mul_cancel_right,
      one_mul] using eq
  simpa using L.mul_mem hw (ht hx)

theorem lift_reflection [IsAlgClosed K] (rankOne : RankOne) (T : TorusChart r J)
    (h : L ≤ J) (ht : T.t.range ≤ L) (hr : GeomReductive L)
    (a b : Weight r) (hp : Positive T L a) (hc : CorootOf T a b)
    (g : GLPoints m K) (hg : g ∈ J)
    (he : ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹)) : g ∈ L := by
  obtain ⟨w,hw,f,e,hwf,hk⟩ := rankOne K m r L hr (restrictChart T h ht) a hp
  apply same_action T h ht g hg w hw
  intro t
  rw [he,← reflection_unique hc w f e hwf hk t]
  exact (e t).symm
