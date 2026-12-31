import Conjectures.LanglandsBridges.Assembly.TraceLevel
import Conjectures.LanglandsBridges.BridgeV2UnramifiedTorusUnitNorm
open Conjectures.LanglandsBridges
namespace V1Assembly.TraceRoute
variable {E Q Γ B : Type} [Group E] [CommGroup Q] [TopologicalSpace Q] [Group Γ] [Group B]

def ArtinUnits (K : Subgroup E) (β : E →* Q) (Iv : Subgroup Γ)
    (s : (Q →* ℂˣ) → Γ →* B) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p)
    (m d r : ℕ) (H : Type) (_ : CommGroup H),
    let U := (PowerSeries k)ˣ
    let φ := PowerSeries.map (iterateFrobenius k p m)
    ∃ (F : (Fin r → U) →* (Fin r → U)) (j : H →* (Fin r → U))
      (q : H →* Q) (art : ↥Iv →* U) (central : (Fin r → ℂˣ) →* B),
      let N := fun z : Fin r → U => ∏ t ∈ Finset.range d, F^[t] z
      0 < m ∧ 0 < d ∧
      (∀ x i, ((F^[d] x) i).val = φ (x i).val) ∧
      Function.Injective j ∧ (∀ h, F (j h) = j h) ∧
      (∀ a ∈ K, ∃ h, q h = β a) ∧
      (∀ u : U, φ u.val = u.val → ∃ g : Iv, art g = u) ∧
      Function.Injective central ∧ Iv ≤ (s 1).ker ∧
      ∀ g : Iv, ∃ t : Fin r → H,
        (∀ i, j (t i) = N (Pi.mulSingle i (art g))) ∧
        ∀ χ, FiniteTwist χ →
          s χ g.val = central (fun i => χ (q (t i))) * s 1 g.val

theorem ArtinUnits.trivial {K : Subgroup E} {β : E →* Q}
    {Iv : Subgroup Γ} {s : (Q →* ℂˣ) → Γ →* B} (D : ArtinUnits K β Iv s)
    (χ : Q →* ℂˣ) (fin : FiniteTwist χ) (ur : Iv ≤ (s χ).ker) :
    ∀ a ∈ K, χ (β a) = 1 := by
  classical
  obtain ⟨k,_,_,p,_,_,m,d,r,H,_,F,j,q,art,central,hm,hd,iter,inj,fixed,lift,sur,faith,base,tw⟩ := D
  intro a ha
  obtain ⟨h,eq⟩ := lift a ha
  obtain ⟨z,_,_,coeff,_,dec⟩ := (BridgeV2UnramifiedTorusUnitNorm k p m d hm hd).2 r F iter |>.2 (j h) (fixed h)
  choose g hg using fun i => sur (z i) (coeff i)
  choose t ht eval using tw
  have prod : h = ∏ i, t (g i) i := by
    apply inj
    rw [map_prod,dec]
    exact Finset.prod_congr rfl (fun i _ => by rw [ht,hg])
  rw [← eq,prod,map_prod,map_prod]
  apply Finset.prod_eq_one
  intro i _
  have aux : (fun b => χ (q (t (g i) b))) = 1 := by
    apply faith
    have e := eval (g i) χ fin
    rw [show s χ (g i).val = 1 from ur (g i).property,
      show s 1 (g i).val = 1 from base (g i).property,mul_one] at e
    rw [map_one]
    exact e.symm
  exact congrFun aux i
#print axioms BridgeV2UnramifiedTorusUnitNorm
#print axioms ArtinUnits.trivial
end V1Assembly.TraceRoute
