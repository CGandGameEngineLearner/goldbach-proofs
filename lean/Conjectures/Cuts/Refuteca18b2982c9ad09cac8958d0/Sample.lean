import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Local
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Approximations
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Cosets
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Iwa
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Norm
namespace TS

set_option maxHeartbeats 400000 in
theorem sample {F : Type} [Field F] (v : ValuationSubring F) [Finite (IsLocalRing.ResidueField v)]
    (V : ValuationSubring (AlgebraicClosure F)) (π : F)
    (hV : V.comap (algebraMap F (AlgebraicClosure F)) = v)
    (hπ : π ∈ v) (hp : π ≠ 0) (hni : π⁻¹ ∉ v)
    (hv : ∀ x : F, x ≠ 0 → ∃ a : ℤ, x / π ^ a ∈ v ∧ (x / π ^ a)⁻¹ ∈ v)
    (hd : ∀ x : F, x ∈ v → x⁻¹ ∉ v → x / π ∈ v) : (by
  classical
  exact
    let I := Fin 2
    let J := Fin 2
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    let σ : Γ →* Equiv.Perm I := 1
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    ∃ (H : Subgroup (M E)ˣ) (K : Subgroup H) (t : E) (z : J → ℂˣ) (b : H) (R : Finset H),
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    (∀ x, x ∈ H ↔ x.val ∈ loc) ∧
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) ∧
    t∈base ∧ t ≠ 0 ∧ (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) ∧
    (∀ x: H, ∃ b e, upper b e ∧ ∃ a∈K, x=b*a) ∧
    (∀ e : X, (1:ℂ) = (∏ i, (z i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
    reps K b R ∧ 1 < R.card) := by
  classical
  intro I J X M pair B Γ q σ E O inc desc loc deg pos base
  obtain ⟨A,H,K,hA,hH,hh,hk⟩ := localData V
  obtain ⟨t,ht,ht0,htO,htn,htm,htv,ι,fi,code,hc⟩ := approx v V π hV hπ hp hni hv hd
  have hmem (x : E) : x ∈ A ↔ x ∈ base := Set.ext_iff.mp hA x
  have hta := (hmem _).mpr ht
  have hq : 0 < q := Nat.card_pos
  obtain ⟨z,hz⟩ := normZ q hq
  obtain ⟨b,R,hr,hn⟩ := big A O H K hh hk t hta ht0 htO htn code
    (fun x hx hxo y hy hyo => hc x ((hmem x).mp hx) hxo y ((hmem y).mp hy) hyo)
  exact ⟨H,K,t,z,b,R,hH,hk,ht,ht0,htm,
    iwasawa A O H K hh hk t hta ht0 (fun x hx => htv x ((hmem x).mp hx)),hz,hr,hn⟩

end TS
