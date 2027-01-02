import Conjectures.LanglandsBridges.Assembly.LiuV4.ConcreteTransport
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


def QS (S : Set (MvPolynomial (ICv.Z I) ℤ)) (d : G F → U I (B F))
    (σ : G F →* Equiv.Perm I) (j : U I E) :=
  ICv.good S j ∧ ∀ x, ICv.good S x →
    (j.inv * x.val * j.val ∈ Loc d σ e ↔ x.val ∈ Loc (splitD F I) σ e)

theorem qs_iff {d : G F → U I (B F)} {j : U I E} {A A' : Subgroup (U I E)}
    (hj : ICv.good S j) (ha : Chart e S d σ j A)
    (ha' : Chart e S (splitD F I) σ 1 A') : QS e S d σ j ↔ A = A' := by
  have h (x) : x ∈ A' ↔ ICv.good S x ∧ x.val ∈ Loc (splitD F I) σ e := by
    rw [ha']
    simp
  constructor
  · intro q
    ext x
    rw [ha,h]
    exact and_congr_right (q.2 x)
  · intro he
    refine ⟨hj,fun x hx => ?_⟩
    have hh := (ha x).symm.trans ((show x ∈ A ↔ x ∈ A' by rw [he]).trans (h x))
    simpa only [hx,true_and] using hh

omit [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E] in
theorem sameImage {A D : Subgroup (U I E)} {C R : Subgroup (U K E)}
    (u : A ≃* C) (v : D ≃* R) (f : Pol I K)
    (hf : ∀ x, ICv.coord (u x).val = applyP f x.val)
    (hv : ∀ x, ICv.coord (v x).val = applyP f x.val) (h : A ≤ D) : C ≤ R := by
  intro x hx
  obtain ⟨a,ha⟩ := u.surjective ⟨x,hx⟩
  let z : D := ⟨a.val,h a.property⟩
  have eq : (v z).val = (u a).val := Units.ext (Matrix.ext fun i j =>
    congrFun ((hv z).trans (hf a).symm) (true,i,j))
  rw [ha] at eq
  exact (show (v z).val = x from eq) ▸ (v z).property

theorem qsTransfer {d : G F → U I (B F)} {l : G F → U K (B F)}
    {j : U I E} {k : U K E} {A A' : Subgroup (U I E)} {D D' : Subgroup (U K E)}
    (hj : ICv.good S j) (hk : ICv.good T k)
    (ha : Chart e S d σ j A) (ha' : Chart e S (splitD F I) σ 1 A')
    (hd : Chart e T l τ k D) (hd' : Chart e T (splitD F K) τ 1 D')
    (u : A ≃* D) (v : A' ≃* D') (f : Pol I K) (r : Pol K I)
    (hf : ∀ x, ICv.coord (u x).val = applyP f x.val)
    (hv : ∀ x, ICv.coord (v x).val = applyP f x.val)
    (hr : ∀ y, ICv.coord (u.symm y).val = applyP r y.val)
    (hw : ∀ y, ICv.coord (v.symm y).val = applyP r y.val) :
    QS e S d σ j ↔ QS e T l τ k := by
  rw [qs_iff e hj ha ha',qs_iff e hk hd hd']
  exact ⟨fun h => le_antisymm (sameImage u v f hf hv h.le) (sameImage v u f hv hf h.ge),
    fun h => le_antisymm (sameImage u.symm v.symm r hr hw h.le)
      (sameImage v.symm u.symm r hw hr h.ge)⟩
#print axioms qsTransfer
end LiuGlobalTransfer.Extension
