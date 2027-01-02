import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeFiniteCut
namespace LiuGlobalTransfer.Prime
open MvPolynomial
set_option maxHeartbeats 5000000
variable {Z A B : Type} [Field B] [Finite Z]
theorem frobeniusCut [IsAlgClosed B] (p : ℕ) [Fact p.Prime] [CharP B p]
    (v : A → Z → B) (T : Set A)
    (cut : ∀ x, (∀ f : MvPolynomial Z B, (∀ y ∈ T, eval (v y) f = 0) → eval (v x) f = 0) → x ∈ T)
    (stable : ∀ x ∈ T, ∃ y ∈ T, ∀ i, v y i = v x i ^ p) :
    ∃ S : Finset (MvPolynomial Z ℤ), ∀ x, x ∈ T ↔ ∀ a ∈ S, eval₂ (Int.castRingHom B) (v x) a = 0 := by
  classical
  apply finiteCut v _ T cut
  let u := (frobeniusEquiv B p).symm.toRingHom
  let W := v '' T
  have van (q : MvPolynomial Z B) :
      (∀ a ∈ W, eval a q = 0) ↔ (∀ x ∈ T, eval (v x) q = 0) :=
    ⟨fun h x hx => h _ ⟨x,hx,rfl⟩,by rintro h _ ⟨x,hx,rfl⟩; exact h x hx⟩
  have st (g : MvPolynomial Z B) (h : ∀ a ∈ W, eval a g = 0) :
      ∀ a ∈ W, eval a (MvPolynomial.map u g) = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,ey⟩ := stable x hx
    have e : u ∘ v y = v x := by
      funext i
      rw [Function.comp_apply,ey]
      exact (frobeniusEquiv B p).symm_apply_apply _
    rw [← e,← MvPolynomial.map_eval,(van g).mp h y hy,map_zero]
  intro f hf
  have k := Parabolic.supportDescent W u st (fun x => ∃ z : ℤ, Int.castRingHom B z = x)
    (fun x hx => intOfFrob p x (by
      exact ((frobeniusEquiv B p).symm_apply_eq.mp hx).symm)) f ((van f).mpr hf)
  simp_rw [van] at k
  refine (Ideal.span_le.mpr ?_) k
  rintro q ⟨hq,hc⟩
  choose c he using hc
  apply Ideal.subset_span
  refine ⟨hq,∑ i ∈ q.support, monomial i (c i),?_⟩
  rw [map_sum]
  simpa only [map_monomial,he] using (MvPolynomial.as_sum q).symm

theorem fieldCut (v : A → Z → B) (T : Set A)
    (cut : ∀ x, (∀ f : MvPolynomial Z B, (∀ y ∈ T, eval (v y) f = 0) → eval (v x) f = 0) → x ∈ T) :
    ∃ S : Finset (MvPolynomial Z B), ∀ x, x ∈ T ↔ ∀ a ∈ S, eval₂ (RingHom.id B) (v x) a = 0 :=
  finiteCut v _ T cut fun f hf => Ideal.subset_span ⟨hf,f,by ext i; rw [coeff_map]; rfl⟩
#print axioms frobeniusCut
#print axioms fieldCut
end LiuGlobalTransfer.Prime
