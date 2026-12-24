import Mathlib
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

/-!
# Task L-center-manuscripts-genus-one-kernel-abscissae

The proof uses the verified community module
Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz. That module gives a computable
list of all rational torsion points of a short Weierstrass curve with rational coefficients
(the Nagell and Lutz bound), with the membership criterion that a point is in the list if and
only if a positive multiple of the point is zero.

Steps of the proof. The function returns the list of the first coordinates of the points in
that list. It is computable because the list is computable and the map of the first
coordinate over a list is primitive recursive. If a positive multiple of a point is zero,
then the point is in the list, so its first coordinate is in the output. The bound 16 on the
multiplier is not necessary for this argument.
-/

theorem Conjectures.CenterManuscripts.GenusOneKernelAbscissae : (by
  classical
  exact let W := fun (a b : ℚ) => (⟨0,0,0,a,b⟩ : WeierstrassCurve ℚ); ∃ k : ℚ × ℚ →. List ℚ, Partrec k ∧ ∀ a b : ℚ, ∀ [h : (W a b).IsElliptic], ∃ v ∈ k (a,b), ∀ x y : ℚ, ∀ p : (W a b).toAffine.Nonsingular x y, ∀ j : ℕ, 1 ≤ j → j ≤ 16 → j • (WeierstrassCurve.Affine.Point.some x y p : (W a b).toAffine.Point) = 0 → x ∈ v) := by
  classical
  intro W
  have h1 : Computable (fun ab : ℚ × ℚ => Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList ab.1 ab.2) :=
    Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.computable_shortTorsionList
  have h2 : Primrec (fun l : List (ℚ × ℚ) => l.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  have h3 : Computable (fun ab : ℚ × ℚ => (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList ab.1 ab.2).map Prod.fst) :=
    h2.to_comp.comp h1
  refine ⟨fun ab => Part.some ((Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList ab.1 ab.2).map Prod.fst), h3.partrec, ?_⟩
  intro a b h
  refine ⟨_, Part.mem_some _, ?_⟩
  intro x y p j hj1 _ hj
  have hmem : (x, y) ∈ Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList a b :=
    (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.mem_shortTorsionList_iff a b x y).mpr ⟨p, j, hj1, hj⟩
  exact List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
