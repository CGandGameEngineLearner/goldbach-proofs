import Conjectures.LanglandsBridges.Assembly.LiuV4.OrbitLevel
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {F E I J K N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {b : J → M I (B F)} {c : N → M K (B F)}
  (e : B F →+* E)

include e in
theorem modelOrbit

    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ y, y ∈ Q ↔ ICv.good T y)
    (t : H ≃* Q) (f : Pol I K) (hf : ∀ x : H, applyP f x.val = ICv.coord (t x).val)
    (r : Pol K I) (hrf : ∀ y : Q, applyP r y.val = ICv.coord (t.symm y).val)

    {A : Subgroup (U I E)} {D : Subgroup (U K E)}
    (ha : ∀ x ∈ A, ICv.good S x) (hd : ∀ y ∈ D, ICv.good T y)
    (u : A ≃* D) (hu : ∀ x, ICv.coord (u x).val = applyP f x.val)
    {L J : Subgroup A} {M N : Subgroup D}
    (hk : ∀ x, x ∈ L ↔ u x ∈ M) (hj : ∀ x, x ∈ J ↔ u x ∈ N) :
    LevelOrbit (ICv.good S) A L J ↔ LevelOrbit (ICv.good T) D M N := by
  let := e.toAlgebra
  obtain ⟨P,hp⟩ := ICv.groupE e S H hH
  obtain ⟨R,hr⟩ := ICv.groupE e T Q hQ
  obtain ⟨w,hw,_,_⟩ := extend e hH hQ t f r hf hrf P R hp hr
  have sub : A ≤ P := fun x hx => (hp _).mpr (ha x hx)
  have sub' : D ≤ R := fun y hy => (hr _).mpr (hd y hy)
  have coh (x : A) (v : P) (hv : x.val = v.val) : (u x).val = (w v).val := by
    have h := hu x
    rw [hv,←hw] at h
    exact Units.ext (Matrix.ext fun i j => congrFun h (true,i,j))
  have ci (y : D) (v : R) (hv : y.val = v.val) : (u.symm y).val = (w.symm v).val := by
    let z : P := ⟨(u.symm y).val,sub (u.symm y).property⟩
    have h := coh (u.symm y) z rfl
    rw [u.apply_symm_apply,hv] at h
    exact congrArg (fun x : P => x.val) (show z = w.symm v from
      w.injective (by rw [w.apply_symm_apply];exact Subtype.ext h.symm))
  rw [← show (fun x => x ∈ P) = ICv.good S from funext fun x => propext (hp x),
      ← show (fun y => y ∈ R) = ICv.good T from funext fun y => propext (hr y)]
  exact ⟨levelMap w u sub sub' coh hk hj,levelMap w.symm u.symm sub' sub ci
    (fun y => by simpa using (hk (u.symm y)).symm)
    (fun y => by simpa using (hj (u.symm y)).symm)⟩
#print axioms modelOrbit
end LiuGlobalTransfer.Extension
