import Mathlib
open Finset Polynomial
open scoped BigOperators Classical

namespace RoughDynamicEvalAux
variable {k : Type} [Field k]

noncomputable def P (S : Finset k) : Polynomial k := ∏ x ∈ S, (X - C x)

theorem Pmonic (S : Finset k) : (P S).Monic := by
  unfold P
  exact monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)

theorem Pdegree (S : Finset k) : (P S).natDegree = S.card := by
  unfold P
  rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
  simp

theorem rootfilter (S : Finset k) (a : Polynomial k) :
    Associated (EuclideanDomain.gcd (P S) a) (P (S.filter (fun x => a.eval x=0))) := by
  classical
  let G := P (S.filter (fun x => a.eval x = 0))
  let H := P (S.filter (fun x => a.eval x ≠ 0))
  let F := P S
  let d := EuclideanDomain.gcd F a
  change Associated d G
  have hprod : G*H=F := by
    unfold G H F P
    exact Finset.prod_filter_mul_prod_filter_not S (fun x => a.eval x=0) _
  have hGa : G ∣ a := by
    unfold G P
    apply Finset.prod_dvd_of_coprime
    · intro x hx y hy hxy
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit
    · intro x hx
      exact Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hx).2
  have hGF : G ∣ F := ⟨H,hprod.symm⟩
  have hGd : G ∣ d := EuclideanDomain.dvd_gcd hGF hGa
  have hcop : IsCoprime H a := by
    unfold H P
    apply IsCoprime.prod_left
    intro x hx
    exact (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
      (fun hd => (Finset.mem_filter.mp hx).2 (Polynomial.dvd_iff_isRoot.mp hd))
  obtain ⟨u,v,huv⟩ := hcop
  have hdF : d ∣ F := EuclideanDomain.gcd_dvd_left F a
  have hda : d ∣ a := EuclideanDomain.gcd_dvd_right F a
  have hdG : d ∣ G := by
    have he : G = u*F+ (v*G)*a := by
      calc
        G = G*1 := by simp
        _ = G*(u*H+v*a) := congrArg (fun t => G*t) huv.symm
        _ = u*F+(v*G)*a := by rw [←hprod]; ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hdF _) (dvd_mul_of_dvd_right hda _)
  exact associated_of_dvd_dvd hdG hGd

theorem trichotomy (S : Finset k) (a : Polynomial k) (hS : S.Nonempty) :
    let F := P S
    let d := EuclideanDomain.gcd F a
    (Associated d 1 ↔ ∀ x ∈ S, a.eval x ≠ 0) ∧
    (Associated d F ↔ ∀ x ∈ S, a.eval x = 0) ∧
    ((¬ Associated d 1 ∧ ¬ Associated d F) →
      0<d.natDegree ∧ d.natDegree<F.natDegree ∧ d∣F) := by
  classical
  let F := P S
  let d := EuclideanDomain.gcd F a
  let T := S.filter (fun x => a.eval x=0)
  let G := P T
  have hG : Associated d G := rootfilter S a
  have hFn : F ≠ 0 := (Pmonic S).ne_zero
  have hGn : G ≠ 0 := (Pmonic T).ne_zero
  have hdf : d ∣ F := EuclideanDomain.gcd_dvd_left F a
  have hdn : d ≠ 0 := fun he => hFn (zero_dvd_iff.mp (he ▸ hdf))
  have hdeg : d.natDegree = T.card := by
    rw [← Pdegree T]
    exact le_antisymm (natDegree_le_of_dvd hG.dvd hGn) (natDegree_le_of_dvd hG.symm.dvd hdn)
  have hdfdeg : F.natDegree = S.card := Pdegree S
  have hfilt : T ⊆ S := Finset.filter_subset _ _
  have hone : Associated d 1 ↔ ∀ x ∈ S, a.eval x ≠ 0 := by
    constructor
    · intro hh x hx hz
      have h0 : d.natDegree=0 := natDegree_eq_zero_of_isUnit (associated_one_iff_isUnit.mp hh)
      have hmem : x∈T := Finset.mem_filter.mpr ⟨hx,hz⟩
      have hp : 0<T.card := Finset.card_pos.mpr ⟨x,hmem⟩
      omega
    · intro hh
      have he : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hh x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      have hG1 : G = 1 := by simp [G,he,P]
      simpa only [hG1] using hG
  have hfull : Associated d F ↔ ∀ x ∈ S, a.eval x = 0 := by
    constructor
    · intro hh
      have hdeg' : d.natDegree = F.natDegree :=
        le_antisymm (natDegree_le_of_dvd hh.dvd hFn) (natDegree_le_of_dvd hh.symm.dvd hdn)
      have he : T = S := Finset.eq_of_subset_of_card_le hfilt (by omega)
      exact Finset.filter_eq_self.mp he
    · intro hh
      have he : T = S := Finset.filter_eq_self.mpr hh
      simpa only [G,he,F] using hG
  change (Associated d 1 ↔ ∀ x ∈ S, a.eval x ≠ 0) ∧
    (Associated d F ↔ ∀ x ∈ S, a.eval x = 0) ∧
    ((¬ Associated d 1 ∧ ¬ Associated d F) → 0 < d.natDegree ∧ d.natDegree < F.natDegree ∧ d ∣ F)
  refine ⟨hone,hfull,?_⟩
  rintro ⟨h1,h2⟩
  refine ⟨?_,?_,hdf⟩
  · by_contra! hz
    have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
    apply h1
    simpa only [G,he,P,Finset.prod_empty] using hG
  · rw [hdeg,hdfdeg]
    apply Finset.card_lt_card
    refine ⟨hfilt,?_⟩
    intro hback
    have he : T=S := Finset.Subset.antisymm hfilt hback
    apply h2
    simpa only [G,he,F] using hG

theorem bezout (F a : Polynomial k) (h : EuclideanDomain.gcd F a=1) :
    ∃ u v : Polynomial k, u*a+v*F=1 := by
  refine ⟨EuclideanDomain.gcdB F a, EuclideanDomain.gcdA F a,?_⟩
  calc
    _ = F*EuclideanDomain.gcdA F a + a*EuclideanDomain.gcdB F a := by ring
    _ = _ := (EuclideanDomain.gcd_eq_gcd_ab F a).symm.trans h

theorem distinctdegree [Fintype k] (g : Polynomial k) (m : ℕ)
    (hg : g.Monic) (hi : Irreducible g) (hm : 1 ≤ m) :
    (g ∣ X^(Fintype.card k^m)-X ↔ g.natDegree ∣ m) := by
  simpa only [Nat.card_eq_fintype_card] using (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=m)).symm
end RoughDynamicEvalAux

theorem Conjectures.Goldbach.RoughDynamicEvalGcdAndDistinctDegree : (by
  classical
  exact
    (∀ (k : Type) [Field k] (S : Finset k) (a : Polynomial k),
      S.Nonempty →
      let F : Polynomial k := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
      let d : Polynomial k := EuclideanDomain.gcd F a
      (Associated d 1 ↔ ∀ x ∈ S, a.eval x ≠ 0) ∧
      (Associated d F ↔ ∀ x ∈ S, a.eval x = 0) ∧
      ((¬ Associated d 1 ∧ ¬ Associated d F) →
        0 < d.natDegree ∧ d.natDegree < F.natDegree ∧ d ∣ F)) ∧
    (∀ (k : Type) [Field k] (S : Finset k) (a : Polynomial k),
      let F : Polynomial k := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
      Associated (EuclideanDomain.gcd F a)
        (∏ x ∈ S.filter (fun x => a.eval x = 0), (Polynomial.X - Polynomial.C x))) ∧
    (∀ (k : Type) [Field k] (F a : Polynomial k),
      EuclideanDomain.gcd F a = 1 → ∃ u v : Polynomial k, u * a + v * F = 1) ∧
    (∀ (k : Type) [Field k] [Fintype k] (g : Polynomial k) (m : ℕ),
      g.Monic → Irreducible g → 1 ≤ m →
      (g ∣ (Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X) ↔ g.natDegree ∣ m))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ S a hS
    exact RoughDynamicEvalAux.trichotomy S a hS
  · intro k _ S a
    exact RoughDynamicEvalAux.rootfilter S a
  · intro k _ F a h
    exact RoughDynamicEvalAux.bezout F a h
  · intro k _ _ g m hg hi hm
    exact RoughDynamicEvalAux.distinctdegree g m hg hi hm

