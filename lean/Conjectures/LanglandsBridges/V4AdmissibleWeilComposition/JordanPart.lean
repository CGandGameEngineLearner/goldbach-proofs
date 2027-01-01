import Conjectures.LanglandsBridges.V4FunEffectiveFrobeniusJordanDescent
open Conjectures.LanglandsBridges FDJordan

namespace AC

/- Uses the power and interpolation argument from V4FunEffectiveFrobeniusJordanDescent. -/
theorem unipotentPart {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (G : Subgroup (GLu k n)) (hG : ∀ x : GLu k n, (∀ f, (∀ y ∈ G, valueP y f = 0) →
      valueP x f = 0) → x ∈ G) (x : GLu k n) (m : ℕ) (hm : 0 < m) (hx : x^m ∈ G) :
    ∃ s u : GLu k n, Commute s u ∧ x = s * u ∧
        Module.End.IsSemisimple s.val.toLin' ∧ IsNilpotent (u.val - 1) ∧ u ∈ G := by
  obtain ⟨a,b,c,e,s,t,_⟩ := BridgeCyclicJordanEnvelope k n x
  obtain ⟨a',b',c',e',s',t',en⟩ := BridgeCyclicJordanEnvelope k n (x^m)
  rw [e,c.mul_pow] at e'
  obtain ⟨_,hb⟩ := FDJordan.unique (c.pow_pow m m) (ssnat _ s _) (unnat _ t _) c' s' t' e'
  refine ⟨a,b,c,e,s,t,hG b ?_⟩
  intro f hf
  apply interp b t m hm.ne'
  intro i
  rw [pow_mul,hb]
  have l := en f (fun r => hf _ (G.pow_mem hx r)) 0 i
  simpa only [valueP,zpow_zero,one_mul,zpow_natCast] using l

end AC
