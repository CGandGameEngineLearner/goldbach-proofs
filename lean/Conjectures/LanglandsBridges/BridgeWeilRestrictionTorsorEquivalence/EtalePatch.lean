import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Glue
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WRT
noncomputable section

variable {Y T W : Scheme.{0}} {n : ℕ} {P : Ps Y}

abbrev copies (T : Scheme.{0}) (n : ℕ) := ∐ (fun _ : Fin n => T)
abbrev ins (T : Scheme.{0}) (i : Fin n) : T ⟶ copies T n := Sigma.ι (fun _ : Fin n => T) i

theorem empty_ext (hP : Presheaf.IsSheaf (J Y) P) {A : Over Y} [IsEmpty A.left]
    (x y : P.obj (op A)) : x = y := by
  have hb : (⊥ : Sieve A) ∈ J Y A := by
    rw [GrothendieckTopology.mem_over_iff, map_bot]
    exact Scheme.zariskiTopology_le_fpqcTopology _ (Scheme.bot_mem_grothendieckTopology A.left)
  apply (((isSheaf_iff_isSheaf_of_type _ P).mp hP).isSeparated _ hb).ext
  exact fun _ _ hf => False.elim hf

set_option maxHeartbeats 400000 in
theorem patch (hP : Presheaf.IsSheaf (J Y) P) (A : Over Y)
    (φ : A.left ⟶ copies T n) (f : A.left ⟶ W) (v : Fin n → (W ⟶ Y))
    (hv : ∀ i, Nonempty (P.obj (op (Over.mk (v i)))))
    (hall : ∀ (Z : Scheme.{0}) (b : Z ⟶ A.left) (i : Fin n) (c : Z ⟶ T),
      b ≫ φ = c ≫ ins T i → b ≫ f ≫ v i = b ≫ A.hom) :
    Nonempty (P.obj (op A)) := by
  classical
  let S := Sieve.ofArrows (fun _ : Fin n => T) (ins T)
  have hS : S ∈ Scheme.fpqcTopology (copies T n) :=
    Scheme.zariskiTopology_le_fpqcTopology _
      (sigmaOpenCover (fun _ : Fin n => T)).mem_grothendieckTopology
  let R := (Sieve.overEquiv A).symm (S.pullback φ)
  have hR : R ∈ J Y A := Scheme.fpqcTopology.overEquiv_symm_mem_over A _
    (Scheme.fpqcTopology.pullback_stable φ hS)
  have each (Z : Over Y) (b : Z ⟶ A) (hb : R b) :
      ∃ (i : Fin n) (c : Z.left ⟶ T) (l : Z ⟶ Over.mk (v i)),
        b.left ≫ φ = c ≫ ins T i ∧ l.left = b.left ≫ f := by
    obtain ⟨i,c,hc⟩ := Sieve.ofArrows.exists (show S (b.left ≫ φ) from hb)
    refine ⟨i,c,Over.homMk (b.left ≫ f) ?_,hc,rfl⟩
    exact (Category.assoc _ _ _).trans ((hall _ _ i c hc).trans (Over.w b))
  choose i c l hfac hl using each
  let a : Presieve.FamilyOfElements P R.arrows :=
    fun Z b hb => P.map (l Z b hb).op (hv (i Z b hb)).some
  have hc : a.Compatible := by
    intro Z Z' V d d' b b' hb hb' he
    have ht : d.left ≫ b.left = d'.left ≫ b'.left := congrArg Over.Hom.left he
    have hsq : CommSq (d.left ≫ c Z b hb) (d'.left ≫ c Z' b' hb')
        (ins T (i Z b hb)) (ins T (i Z' b' hb')) := by
      constructor
      rw [Category.assoc, Category.assoc, ← hfac, ← hfac, ← Category.assoc, ht, Category.assoc]
    by_cases hij : i Z b hb = i Z' b' hb'
    · dsimp only [a]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have aux (j j' : Fin n) (h : j = j')
          (k : V ⟶ Over.mk (v j)) (k' : V ⟶ Over.mk (v j')) (hh : k.left = k'.left) :
          P.map k.op (hv j).some = P.map k'.op (hv j').some := by
        subst j'
        rw [show k = k' from Over.OverMorphism.ext hh]
      refine aux _ _ hij _ _ ?_
      simp only [Over.comp_left, hl, ← Category.assoc, ht]
    · haveI : IsEmpty V.left := isEmpty_of_commSq_sigmaι_of_ne
        (g := fun _ : Fin n => T) hsq hij
      exact empty_ext hP _ _
  exact ⟨(((isSheaf_iff_isSheaf_of_type _ P).mp hP) R hR).amalgamate a hc⟩

end
end WRT
