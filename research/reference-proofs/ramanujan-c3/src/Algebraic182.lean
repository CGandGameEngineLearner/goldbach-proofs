import Constants182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
attribute [local instance] ring domain dvr char finite complete field algebra frac
variable (M N : LocalModel p E)

abbrev extended := M.emb.comp M.laurent.toRingHom
abbrev coeffMap := M.extended.comp ((inc M.k).comp PowerSeries.C)

theorem extended_alg : let _ := M.extended.toAlgebra
    Algebra.IsAlgebraic (LaurentSeries M.k) E := by
  let _ := M.extended.toAlgebra
  let _ := M.laurent.toRingHom.toAlgebra
  let _ := M.emb.toAlgebra
  let _ : IsScalarTower (LaurentSeries M.k) M.L E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra.IsAlgebraic M.L E := M.alg
  let _ : Algebra.IsAlgebraic (LaurentSeries M.k) M.L := by
    have h := M.laurent.toRingHom.isIntegral_of_surjective M.laurent.surjective
    exact ⟨fun x => (show IsIntegral (LaurentSeries M.k) x from h x).isAlgebraic⟩
  exact Algebra.IsAlgebraic.trans _ M.L _

theorem constant_alg {B : Type} [Field B] [Algebra (ZMod p) B]
    [Algebra.IsAlgebraic (ZMod p) B] (i : M.k →+* B) :
    let _ := i.toAlgebra
    Algebra.IsAlgebraic M.k B := by
  let _ := i.toAlgebra
  let _ : CharP M.k p := CharP.of_ringHom_of_ne_zero (residue M.R) p (Fact.out : p.Prime).ne_zero
  let _ := ZMod.algebra M.k p
  let _ : IsScalarTower (ZMod p) M.k B := IsScalarTower.of_algebraMap_eq
    (fun x => DFunLike.congr_fun (show algebraMap (ZMod p) B =
      i.comp (algebraMap (ZMod p) M.k) from Subsingleton.elim _ _) x)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod p) _
#print axioms extended_alg
#print axioms constant_alg
