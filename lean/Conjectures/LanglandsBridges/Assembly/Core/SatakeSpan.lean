import Conjectures.LanglandsBridges.Assembly.Core.AdjointBuild
open Module
noncomputable section
namespace LiuAssembly.ProperLevi
variable {X W J : Type} [CommGroup X] [Group W] [Fintype W]
  (σ : W →* MulAut X) (P : J → MonoidAlgebra ℂ X) (height : X → ℕ)

def Symmetric (Q : MonoidAlgebra ℂ X) : Prop :=
  ∀ w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom Q = Q

theorem Symmetric.coeff_eq {σ : W →* MulAut X} {Q : MonoidAlgebra ℂ X}
    (h : Symmetric σ Q) (w : W) (x : X) : Q.coeff (σ w x) = Q.coeff x := by
  have e := congrArg (fun p : MonoidAlgebra ℂ X => p.coeff (σ w x)) (h w)
  simp only [MonoidAlgebra.mapDomainAlgHom_apply] at e
  change (Finsupp.mapDomain (⇑(σ w)) Q.coeff) ((σ w) x) = Q.coeff ((σ w) x) at e
  rw [Finsupp.mapDomain_apply_of_injective (σ w).injective] at e
  exact e.symm

theorem satake_span (hi : ∀ j, Symmetric σ (P j))
    (tri : ∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      height x < height m ∨ ∃ w, x = σ w m)
    (Q : MonoidAlgebra ℂ X) (hq : Symmetric σ Q) :
    Q ∈ Submodule.span ℂ (Set.range P) := by
  classical
  let L := Submodule.span ℂ (Set.range P)
  have aux (n : ℕ) (R : MonoidAlgebra ℂ X) (hr : Symmetric σ R)
      (bound : ∀ x, R.coeff x ≠ 0 → height x < n) : R ∈ L := by
    induction n generalizing R with
    | zero =>
      have hz : R = 0 := by
        ext x
        by_contra h
        exact Nat.not_lt_zero _ (bound x h)
      rw [hz]
      exact L.zero_mem
    | succ n ih =>
      suffices ∀ (T : Finset X) (S : MonoidAlgebra ℂ X), Symmetric σ S →
          (∀ x, S.coeff x ≠ 0 → height x < n ∨ (height x = n ∧ x ∈ T)) → S ∈ L by
        exact this R.coeff.support R hr fun x hx => (Nat.lt_or_eq_of_le
          (Nat.le_of_lt_succ (bound x hx))).imp_right fun e => ⟨e,Finsupp.mem_support_iff.mpr hx⟩
      intro T
      induction T using Finset.strongInductionOn with
      | _ T rec =>
        intro S hs hb
        by_cases low : ∀ x, S.coeff x ≠ 0 → height x < n
        · exact ih S hs low
        push Not at low
        obtain ⟨m,hm,hge⟩ := low
        obtain ⟨hmt,hmem⟩ := (hb m hm).resolve_left (not_lt.mpr hge)
        obtain ⟨j,hj,hp⟩ := tri m
        let c := S.coeff m / (P j).coeff m
        let A := S - c • P j
        have ha : Symmetric σ A := by
          intro w
          unfold A
          rw [map_sub,map_smul,hs w,hi j w]
        have cf (x) : A.coeff x = S.coeff x - c * (P j).coeff x := by
          simp [A,MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_smul]
        have van (w) : A.coeff (σ w m) = 0 := by
          rw [cf,hs.coeff_eq,(hi j).coeff_eq,show c = S.coeff m / (P j).coeff m from rfl,div_mul_cancel₀ _ hj,sub_self]
        have inL : A ∈ L := by
          apply rec (T.erase m) (Finset.erase_ssubset hmem) A ha
          intro x hx
          have hn : x ≠ m := by
            rintro rfl
            exact hx (by simpa using van 1)
          by_cases h : (P j).coeff x = 0
          · rw [cf,h,mul_zero,sub_zero] at hx
            exact (hb x hx).imp_right fun h' => ⟨h'.1,Finset.mem_erase.mpr ⟨hn,h'.2⟩⟩
          rcases hp x h with l | ⟨w,rfl⟩
          · exact Or.inl (hmt ▸ l)
          · exact (hx (van w)).elim
        have hz := L.add_mem inL (L.smul_mem c (Submodule.subset_span (Set.mem_range_self j)))
        simpa only [A,sub_add_cancel] using hz
  apply aux (Q.coeff.support.sup height + 1) Q hq
  intro x hx
  exact Nat.lt_succ_of_le (Finset.le_sup (f := height) (Finsupp.mem_support_iff.mpr hx))
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.satake_span
