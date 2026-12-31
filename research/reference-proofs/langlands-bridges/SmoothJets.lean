import Mathlib
namespace V1Assembly
open Algebra
variable {k A S : Type} [CommRing k] [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
  (I : Ideal S)
noncomputable def reduceJet (n : ℕ) (x : A →ₐ[k] S ⧸ I^(n+2)) : A →ₐ[k] S ⧸ I^(n+1) :=
  (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (n+1).le_succ)).comp x

set_option backward.isDefEq.respectTransparency.types false in
theorem jetSurj [FormallySmooth k A] (n : ℕ) :
    Function.Surjective (reduceJet (k:=k) (A:=A) I n) := by
  intro x
  let J : Ideal (S ⧸ I^(n+2)) := (I^(n+1)).map (Ideal.Quotient.mkₐ k (I^(n+2)))
  have hj : J^2 = 0 := by
    unfold J
    rw [← Ideal.map_pow, Submodule.zero_eq_bot, ← pow_mul]
    exact eq_bot_mono (Ideal.map_mono <| Ideal.pow_le_pow_right (by omega))
      (Ideal.map_quotient_self _)
  let e := DoubleQuot.quotQuotEquivQuotOfLEₐ k
    (Ideal.pow_le_pow_right (I:=I) (n+1).le_succ)
  obtain ⟨y,hy⟩ := FormallySmooth.exists_lift J ⟨2,hj⟩ (e.symm.toAlgHom.comp x)
  refine ⟨y,?_⟩
  unfold reduceJet
  rw [← DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ,AlgHom.comp_assoc,hy]
  ext
  simp [e]

theorem jetLimit [IsAdicComplete I S] (x : ∀ n : ℕ, A →ₐ[k] S ⧸ I^(n+1))
    (compat : ∀ n, reduceJet I n (x (n+1)) = x n) :
    ∃! a : A →ₐ[k] S, ∀ n, (Ideal.Quotient.mkₐ k (I^(n+1))).comp a = x n := by
  have : Subsingleton (S ⧸ I^0) := by simp
  let y : ∀ n : ℕ, A →ₐ[k] S ⧸ I^n := fun n => match n with
    | 0 => default
    | m+1 => x m
  have step (n : ℕ) : (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right n.le_succ)).comp
      (y (n+1)) = y n := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n => exact compat n
  have hy {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h)).comp (y n) = y m := by
    induction h with
    | refl =>
      ext a
      obtain ⟨b,hb⟩ := Ideal.Quotient.mkₐ_surjective k (I^m) (y m a)
      rw [AlgHom.comp_apply,← hb]
      rfl
    | @step n h ih =>
      rw [← Ideal.Quotient.factorₐ_comp k (Ideal.pow_le_pow_right (I:=I) n.le_succ)
        (Ideal.pow_le_pow_right h),AlgHom.comp_assoc,step,ih]
  refine ⟨IsAdicComplete.liftAlgHom I y hy,fun n => IsAdicComplete.mkₐ_comp_liftAlgHom I y hy (n+1),?_⟩
  intro a ha
  have he : ∀ n, (Ideal.Quotient.mkₐ k (I^n)).comp a = y n := by
    rintro (_|n)
    · exact Subsingleton.elim _ _
    · exact ha n
  have h := IsAdicComplete.eq_liftRingHom I (fun n => (y n).toRingHom)
    (fun h => congrArg AlgHom.toRingHom (hy h)) a.toRingHom (fun n => congrArg AlgHom.toRingHom (he n))
  exact AlgHom.ext (fun b => DFunLike.congr_fun h b)
#print axioms jetLimit
#print axioms jetSurj

noncomputable def tIdeal (L : Type) [Field L] : Ideal (PowerSeries L) :=
  Ideal.span {PowerSeries.X}

section
variable {L K : Type} [Field L] [Group K] {G : ℕ → Type} [∀ n, Group (G n)]
  {p : ∀ n, G (n+1) →* G n} {r : ∀ n, K →* G n}

def ArcChart (L : Type) [Field L] (p : ∀ n, G (n+1) →* G n) (r : ∀ n, K →* G n) : Prop :=
  let O := PowerSeries L
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : FormallySmooth O B)
    (arc : K ≃ (B →ₐ[O] O)) (jet : ∀ n, G n ≃ (B →ₐ[O] O ⧸ (tIdeal L)^(n+1))),
    (∀ n x, jet n (p n x) = reduceJet (tIdeal L) n (jet (n+1) x)) ∧
    ∀ n a, jet n (r n a) = (Ideal.Quotient.mkₐ O ((tIdeal L)^(n+1))).comp (arc a)

theorem arcTower (chart : ArcChart L p r) :
    (∀ n, Function.Surjective (p n)) ∧
    (∀ n x, p n (r (n+1) x) = r n x) ∧
    (∀ x : ∀ n, G n, (∀ n, p n (x (n+1)) = x n) → ∃! a : K, ∀ n, r n a = x n) := by
  obtain ⟨B,_,_,_,arc,jet,jp,jr⟩ := chart
  have : IsAdicComplete (tIdeal L) (PowerSeries L) := by unfold tIdeal; infer_instance
  refine ⟨?_,?_,?_⟩
  · intro n x
    obtain ⟨y,hy⟩ := jetSurj (tIdeal L) n (jet n x)
    refine ⟨(jet (n+1)).symm y,(jet n).injective ?_⟩
    rw [jp,Equiv.apply_symm_apply,hy]
  · intro n x
    apply (jet n).injective
    rw [jp,jr,jr,reduceJet,← AlgHom.comp_assoc,Ideal.Quotient.factorₐ_comp_mk]
  · intro x hx
    obtain ⟨a,ha,uniq⟩ := jetLimit (tIdeal L) (fun n => jet n (x n))
      (fun n => (jp n (x (n+1))).symm.trans (congrArg (jet n) (hx n)))
    refine ⟨arc.symm a,?_,?_⟩
    · intro n
      apply (jet n).injective
      rw [jr,Equiv.apply_symm_apply,ha]
    · intro b hb
      apply arc.injective
      rw [Equiv.apply_symm_apply]
      exact uniq (arc b) (fun n => (jr n b).symm.trans (congrArg (jet n) (hb n)))
#print axioms arcTower
end
end V1Assembly
