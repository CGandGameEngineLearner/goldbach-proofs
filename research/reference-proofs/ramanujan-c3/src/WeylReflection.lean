import TorusShear
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] {m r : ℕ} {J : Subgroup (GLPoints m K)} {T : TorusChart r J}

omit [IsAlgClosed K] in
theorem reflected_weight {a b : Weight r} (h : pairing b a = 2) (t : SplitPoints r K) :
    wtEval b (t * coEval a (wtEval b t)⁻¹) = wtEval (-b) t := by
  have e : ∀ x y : SplitPoints r K, wtEval b (x*y) = wtEval b x * wtEval b y := by
    intros
    simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  rw [e,eval_pair,h,show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval]]
  group

theorem normalizer_unique (g : GLPoints m K) (q : SplitPoints r K → SplitPoints r K)
    (h : ∀ t, g * T.t t * g⁻¹ = T.t (q t)) (b : Weight r)
    (hw : ∀ t, wtEval b (q t) = wtEval b t)
    (hk : ∀ t, wtEval b t = 1 → q t = t) : ∀ t, q t = t := by
  let Q : SplitPoints r K →* SplitPoints r K := {
    toFun := q
    map_one' := hk 1 (by simp [wtEval])
    map_mul' := fun x y => T.injective (by rw [map_mul,← h,← h,← h,map_mul]; group) }
  let δ := Q / MonoidHom.id _
  have he (t) : δ t = q t / t := rfl
  have hz (t) : δ (δ t) = 1 := by
    rw [he,hk,div_self']
    rw [he,show wtEval b (q t / t) = wtEval b (q t) / wtEval b t by
      simp [wtEval,div_zpow,Finset.prod_div_distrib],hw,div_self']
  intro t
  apply div_eq_one.mp
  exact normalizer_shear (T := T) g δ hz (fun s => by rw [h,he,mul_div_cancel ] ) t

theorem reflection_unique {a b : Weight r} (hc : CorootOf T b a)
    (w : GLPoints m K) (f : SplitPoints r K → SplitPoints r K)
    (h : ∀ t, w * T.t t * w⁻¹ = T.t (f t))
    (hw : ∀ t, wtEval b (f t) = (wtEval b t)⁻¹)
    (hk : ∀ t, wtEval b t = 1 → f t = t) (t : SplitPoints r K) :
    f t = t * coEval a (wtEval b t)⁻¹ := by
  obtain ⟨hp,g,_,hg⟩ := hc
  let s := fun x : SplitPoints r K => x * coEval a (wtEval b x)⁻¹
  have hs (x) : wtEval b (s x) = (wtEval b x)⁻¹ := by
    exact (reflected_weight hp x).trans (by simp [wtEval])
  have eq : ∀ x, f (s x) = x := by
    apply normalizer_unique (T := T) (w*g) (fun x => f (s x)) _ b
    · intro x
      rw [hw,hs,inv_inv]
    · intro x hx
      have e : s x = x := by simp [s,hx]; funext i; simp [coEval]
      rw [e,hk x hx]
    · intro x
      rw [← h,show T.t (s x) = _ from (hg x).symm]
      group
  have inv : s (s t) = t := by
    change s t * coEval a (wtEval b (s t))⁻¹ = t
    rw [hs,inv_inv]
    ext i : 1
    simp [s,coEval,mul_assoc]
  simpa only [inv] using eq (s t)
