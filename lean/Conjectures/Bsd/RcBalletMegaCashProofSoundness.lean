import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Cash.Proof

namespace CertificateCheck
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma nn {k : Kind} {x : K} (h : Holds k x) : 0 ≤ x := by
  cases k <;> simp only [Holds] at h
  · exact h.ge
  · exact h.le
  · exact h

lemma valid (ρ : ℕ → K) (fs : List Conjectures.Bsd.RcBalletMega.Cash.Proof.Fact)
    (h : ∀ f ∈ fs, Fact.HoldsAt ρ f)
    (t : Conjectures.Bsd.RcBalletMega.Cash.Proof.Fact) (c : Cert)
    (hv : c.Valid ρ fs t) : t.HoldsAt ρ := by
  induction c generalizing t <;> rw [Cert.Valid] at hv <;> unfold Fact.HoldsAt
  case zero => rw [hv.1]; exact hv.2
  case hyp i =>
    obtain ⟨f,hi,hk,he⟩ := hv
    rw [← hk,← he]
    exact h f (List.mem_of_getElem? hi)
  case scale a c ih =>
    obtain ⟨f,hf,ha,hk,he⟩ := hv
    have hp := ih f hf
    unfold Fact.HoldsAt at hp
    rw [← hk,he]
    cases H : f.kind <;> rw [H] at hp
    · exact mul_eq_zero_of_right _ hp
    · exact mul_pos ha hp
    · exact mul_nonneg ha.le hp
  case add l r il ir =>
    obtain ⟨f,g,hf,hg,he,hk⟩ := hv
    have u := il f hf
    have v := ir g hg
    unfold Fact.HoldsAt at u v
    have hu := nn u
    have hw := nn v
    rw [he]
    rcases hk with ⟨e,b,c⟩|⟨e,b|c⟩|e
    · rw [e]; rw [b] at u; rw [c] at v
      simp only [Holds] at u v ⊢
      rw [u,v,add_zero]
    · rw [e]; rw [b] at u; exact add_pos_of_pos_of_nonneg u hw
    · rw [e]; rw [c] at v; exact add_pos_of_nonneg_of_pos hu v
    · rw [e]; exact add_nonneg hu hw
  case mul l r il ir =>
    obtain ⟨f,g,hf,hg,he,hk⟩ := hv
    have u := il f hf
    have v := ir g hg
    unfold Fact.HoldsAt at u v
    rw [he]
    rcases hk with ⟨e,b|c⟩|⟨e,b,c⟩|e
    · rw [e]; rw [b] at u; exact mul_eq_zero_of_left u _
    · rw [e]; rw [c] at v; exact mul_eq_zero_of_right _ v
    · rw [e]; rw [b] at u; rw [c] at v; exact mul_pos u v
    · rw [e]; exact mul_nonneg (nn u) (nn v)
  case square a =>
    rw [hv.1,hv.2]
    exact mul_self_nonneg _

end CertificateCheck

theorem Conjectures.Bsd.RcBalletMegaCashProofSoundness : (
Conjectures.Bsd.RcBalletMega.Targets.CashProofCertSoundness
) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro K _ _ _ a b c h
    simp only [Q.okAdd, Nat.add_eq, beq_iff_eq] at h
    have u := congrArg (Nat.cast : ℕ → K) h
    push_cast at u
    unfold Q.val
    field_simp
    linear_combination u
  · intro K _ _ _ a b c h
    simp only [Q.okMul, Nat.add_eq, beq_iff_eq] at h
    have u := congrArg (Nat.cast : ℕ → K) h
    push_cast at u
    unfold Q.val
    field_simp
    linear_combination u
  · intro K _ _ _ a h
    have ha : a.n < a.p := Nat.ble_eq.mp h
    exact div_pos (sub_pos.mpr (by exact_mod_cast ha)) (by positivity)
  · intro K _ _ _ a h
    simp only [Q.okZero,beq_iff_eq] at h
    simp [Q.val,h]
  · intro K _ _ _ a b h
    simp only [Q.okNeg, Nat.add_eq, beq_iff_eq] at h
    have u := congrArg (Nat.cast : ℕ → K) h
    push_cast at u
    unfold Q.val
    field_simp
    linear_combination u
  · intro K _ _ _ ρ fs t c h hv
    exact CertificateCheck.valid ρ fs h t c hv
  · refine ⟨?_,fun x => ⟨Int.floor_le x,Int.lt_floor_add_one x⟩,
      fun x => ⟨Int.le_ceil x,Int.ceil_lt_add_one x⟩,Real.norm_eq_abs,Real.dist_eq⟩
    intro x
    rcases lt_or_ge x 0 with hx|hx
    · exact ⟨Real.sqrt_nonneg _,hx.le.trans (sq_nonneg _),.inl hx,
        .inl (Real.sqrt_eq_zero_of_nonpos hx.le),.inl hx.le⟩
    refine ⟨Real.sqrt_nonneg _,(Real.sq_sqrt hx).ge,.inr (Real.sq_sqrt hx),?_,?_⟩
    · exact or_iff_not_imp_right.mpr fun h => Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)
    · exact or_iff_not_imp_left.mpr fun h => Real.sqrt_pos.mpr (not_le.mp h)
