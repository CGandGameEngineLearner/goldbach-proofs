import Conjectures.LanglandsBridges.Assembly.LiuV4.ChartTopology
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

theorem chartTransfer (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hoτ : IsOpen (τ.ker : Set (G F)))
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ y, y ∈ Q ↔ ICv.good T y)
    (t : H ≃* Q) (f : Pol I K) (hf : ∀ x : H, applyP f x.val = ICv.coord (t x).val)
    (r : Pol K I) (hrf : ∀ y : Q, applyP r y.val = ICv.coord (t.symm y).val)
    (hs : Permutes σ τ t)
    (d : G F → H) (hb : Frame H (fun g => (d g).val) σ b)
    (hc : Frame Q (fun g => (t (d g)).val) τ c)

    (j : U I E) (hj : ICv.good S j) (A : Subgroup (U I E))
    (ha : Chart e S (fun g => (d g).val) σ j A) :
    ∃ (k : U K E) (D : Subgroup (U K E)), ICv.good T k ∧ ICv.coord k = applyP f j ∧
      Chart e T (fun g => (t (d g)).val) τ k D ∧
      ∃ u : A ≃* D, Continuous u ∧ Continuous u.symm ∧
      (∀ x, ICv.coord (u x).val = applyP f x.val) ∧
      (∀ y, ICv.coord (u.symm y).val = applyP r y.val) ∧
      (∀ (x : A) (O : Subring E), (∀ i, ICv.coord x.val i ∈ O) ↔ ∀ i, ICv.coord (u x).val i ∈ O) ∧
      (∀ (x : A) (v : H), x.val = j * ICv.mp e v.val * j⁻¹ →
        (u x).val = k * ICv.mp e (t v).val * k⁻¹) := by
  let := e.toAlgebra
  obtain ⟨P,hp⟩ := ICv.groupE e S H hH
  obtain ⟨R,hr⟩ := ICv.groupE e T Q hQ
  obtain ⟨w,hw,hw',_,nat⟩ := extend e hH hQ t f r hf hrf P R hp hr
  let j' : P := ⟨j,(hp _).mpr hj⟩
  obtain ⟨D,hd⟩ := chartExists e hQ (fun g => (t (d g)).val) τ (w j').val
  obtain ⟨u,hu,hu',integ,coh⟩ := chartIso e p ho hoτ hH hQ t f hf r hrf hs d hb hc
    hp hr w hw hw' j' A D ha hd
  refine ⟨(w j').val,D,(hr _).mp (w j').property,hw j',hd,u,polyContinuous f u hu,
    polyContinuous r u.symm hu',hu,hu',integ,?_⟩
  intro x v hv
  let a : P := ⟨ICv.mp e v.val,(hp _).mpr (ICv.go e ((hH _).mp v.property))⟩
  rw [coh x (j' * a * j'⁻¹) hv,map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,
    Subgroup.coe_inv,nat v a rfl]
#print axioms chartTransfer
end LiuGlobalTransfer.Extension
