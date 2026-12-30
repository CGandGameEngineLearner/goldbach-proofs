import MatrixSample120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  {U : GroupModel F n} (j : U.geom ≤ P.model.geom)

def translated (y : G.group.adelic) (u : U.adelic) :=
  y⁻¹ * P.transfer (adelicMap j u) * y

theorem translation_at (y : G.group.adelic) (u : U.adelic) (v : Ramanujan.Place F) :
    (translated P j y u v).val =
      ((y v).val⁻¹ * P.b v) * (u v).val * ((y v).val⁻¹ * P.b v)⁻¹ := by
  change (y v).val⁻¹ * (P.transfer (adelicMap j u) v).val * (y v).val = _
  rw [P.coordinates (adelicMap j u) v]
  change (y v).val⁻¹ * (P.b v * (u v).val * (P.b v)⁻¹) * (y v).val = _
  group

theorem sum_at (S : Finset ℕ) (z : ℕ → Adeles F) (v : Ramanujan.Place F) :
    (∑ i ∈ S, z i) v = ∑ i ∈ S, z i v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s hs ih =>
    rw [Finset.sum_insert hs,Finset.sum_insert hs,← ih]
    rfl

theorem transfer_mix (y : G.group.adelic) (u : U.adelic) (z : ℕ → U.adelic)
    (S : Finset ℕ) (w : ℕ → Adeles F)
    (h : ∀ v, mix (u v).val (fun i => (z i v).val) S (fun i => w i v)) (r : MatrixSlot n) :
    slot G.group (translated P j y u) r =
      ∑ i ∈ S, w i * slot G.group (translated P j y (z i)) r := by
  apply RestrictedProduct.ext
  intro v
  rw [sum_at S (fun i => w i * slot G.group (translated P j y (z i)) r) v]
  change entriesInv (translated P j y u v).val r =
    ∑ i ∈ S, w i v * entriesInv (translated P j y (z i) v).val r
  simp_rw [translation_at]
  exact mix_conj _ _ _ _ _ (h v) r

#print axioms transfer_mix
