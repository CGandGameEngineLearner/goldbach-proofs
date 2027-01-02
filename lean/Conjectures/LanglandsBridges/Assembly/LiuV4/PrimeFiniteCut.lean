import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspSupportDescent
namespace LiuGlobalTransfer.Prime
open MvPolynomial
set_option maxHeartbeats 4000000
variable {Z B : Type} [Field B]
theorem finiteCut [Finite Z] {A R : Type} [CommRing R] (v : A → Z → B)
    (e : R →+* B) (T : Set A)
    (cut : ∀ x, (∀ f : MvPolynomial Z B, (∀ y ∈ T, eval (v y) f = 0) → eval (v x) f = 0) → x ∈ T)
    (gen : ∀ f : MvPolynomial Z B, (∀ y ∈ T, eval (v y) f = 0) →
      f ∈ Ideal.span {q | (∀ y ∈ T, eval (v y) q = 0) ∧ ∃ a, MvPolynomial.map e a = q}) :
    ∃ S : Finset (MvPolynomial Z R), ∀ x, x ∈ T ↔ ∀ a ∈ S, eval₂ e (v x) a = 0 := by
  classical
  let U := {q : MvPolynomial Z B | (∀ y ∈ T, eval (v y) q = 0) ∧ ∃ a, MvPolynomial.map e a = q}
  obtain ⟨s,hs,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=MvPolynomial Z B) U).mp
    (IsNoetherian.noetherian _)
  choose a ha using fun q : ↥s => (hs q.property).2
  refine ⟨Finset.univ.image a,fun x => ?_⟩
  simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
  constructor
  · intro hx q
    have h := (hs q.property).1 x hx
    rw [← ha q,eval_map] at h
    exact h
  · intro hx
    apply cut
    intro f hf
    have h : f ∈ Ideal.span U := gen f hf
    rw [show Ideal.span U = Ideal.span (↑s : Set _) from eq] at h
    change f ∈ RingHom.ker (eval (v x))
    refine (Ideal.span_le.mpr ?_) h
    intro q hq
    apply RingHom.mem_ker.mpr
    rw [← show _ = q from ha ⟨q,hq⟩,eval_map]
    exact @hx ⟨q,hq⟩

theorem intOfFrob (p : ℕ) [Fact p.Prime] [CharP B p] (x : B)
    (h : frobenius B p x = x) : ∃ z : ℤ, Int.castRingHom B z = x := by
  let i : ZMod p →+* B := ZMod.castHom (dvd_refl p) B
  have hx : x ∈ (⊥ : Subfield B) := (Subfield.mem_bot_iff_pow_eq_self B p).mpr h
  obtain ⟨a,rfl⟩ := (show x ∈ i.fieldRange from (show (⊥ : Subfield B) ≤ i.fieldRange from bot_le) hx)
  refine ⟨a.val,?_⟩
  simpa only [Int.coe_castRingHom,Int.cast_natCast,map_natCast] using congrArg i (ZMod.natCast_zmod_val a)
#print axioms finiteCut
#print axioms intOfFrob
end LiuGlobalTransfer.Prime
