import Conjectures.LanglandsBridges.Assembly.LiuV4.ChartMap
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

theorem chartIso (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hoτ : IsOpen (τ.ker : Set (G F)))
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ y, y ∈ Q ↔ ICv.good T y)
    (t : H ≃* Q) (f : Pol I K) (hf : ∀ x : H, applyP f x.val = ICv.coord (t x).val)
    (r : Pol K I) (hrf : ∀ y : Q, applyP r y.val = ICv.coord (t.symm y).val)
    (hs : Permutes σ τ t)
    (d : G F → H) (hb : Frame H (fun g => (d g).val) σ b)
    (hc : Frame Q (fun g => (t (d g)).val) τ c)
    {P : Subgroup (U I E)} {R : Subgroup (U K E)}
    (hp : ∀ x, x ∈ P ↔ ICv.good S x) (hr : ∀ y, y ∈ R ↔ ICv.good T y)
    (w : P ≃* R) (hw : ∀ x, ICv.coord (w x).val = applyP f x.val)
    (hw' : ∀ y, ICv.coord (w.symm y).val = applyP r y.val)
    (j : P) (A : Subgroup (U I E)) (D : Subgroup (U K E))
    (ha : Chart e S (fun g => (d g).val) σ j.val A)
    (hd : Chart e T (fun g => (t (d g)).val) τ (w j).val D)

    : ∃ u : A ≃* D,
      (∀ x, ICv.coord (u x).val = applyP f x.val) ∧
      (∀ y, ICv.coord (u.symm y).val = applyP r y.val) ∧
      (∀ (x : A) (O : Subring E), (∀ i, ICv.coord x.val i ∈ O) ↔ ∀ i, ICv.coord (u x).val i ∈ O) ∧
      (∀ (x : A) (v : P), x.val = v.val → (u x).val = (w v).val) := by
  let a : A → P := fun x => ⟨x.val,(hp _).mpr ((ha _).mp x.property).1⟩
  let z : D → R := fun y => ⟨y.val,(hr _).mpr ((hd _).mp y.property).1⟩
  have h1 (x : A) : (w (a x)).val ∈ D :=
    chartMap e p ho hH hQ t f hf hs d hb hc hp hr w hw j A D ha hd (a x) x.property
  have h2 (y : D) : (w.symm (z y)).val ∈ A := by
    have ht : (fun g => (t.symm (t (d g))).val) = fun g => (d g).val := by simp
    apply chartMap e p hoτ hQ hH t.symm r hrf hs.symm (fun g => t (d g)) hc
      (by rw [ht]; exact hb : Frame H _ σ b) hr hp w.symm hw' (w j) D A hd
      (by rw [ht,w.symm_apply_apply]; exact ha) (z y) y.property
  let u : A ≃* D := {
    toFun := fun x => ⟨_,h1 x⟩
    invFun := fun y => ⟨_,h2 y⟩
    left_inv := fun x => Subtype.ext (congrArg (fun q : P => q.val) (w.symm_apply_apply (a x)))
    right_inv := fun y => Subtype.ext (congrArg (fun q : R => q.val) (w.apply_symm_apply (z y)))
    map_mul' := fun x y => Subtype.ext (congrArg (fun q : R => q.val) (map_mul w (a x) (a y))) }
  refine ⟨u,fun x => hw (a x),fun y => hw' (z y),?_,?_⟩
  · exact (compareCoordinates (fun x : A => ICv.coord x.val) (fun y : D => ICv.coord y.val) u
      (fun i => ⟨f i,fun x => congrFun (hw (a x)) i⟩)
      (fun i => ⟨r i,fun y => congrFun (hw' (z y)) i⟩)).1
  · intro x v hv
    exact congrArg (fun q => (w q).val) (show a x = v from Subtype.ext hv)
#print axioms chartIso
end LiuGlobalTransfer.Extension
