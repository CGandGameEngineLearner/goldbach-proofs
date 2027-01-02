import Conjectures.LanglandsBridges.Assembly.LiuV4.FormGround
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension
set_option maxHeartbeats 6000000
variable {F E I J N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm J} {d : G F → U J (B F)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U J (B F))} {c : N → M J (B F)}
  {S : Set (MvPolynomial (ICv.Z J) ℤ)}
theorem localEquiv (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hH : ClosedModel H) (hQ : ClosedModel Q) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hc : Frame Q d σ c) (t : H ≃* Q) (f : Code I J (B F)) (b : Code J I (B F))
    (hf : Realizes f t) (hb : Realizes b t.symm)
    (sf : SeparableCode F f) (sb : SeparableCode F b)
    (hs : ∀ g : G F, Lifts t g.toRingHom (σ g) (d g))
    (e : B F →+* E) (A : Subgroup (U J E))
    (ha : ∀ y, y ∈ A ↔ ICv.good S y ∧ y.val ∈ Loc d σ e) :
    ∃ u : localGroup e hH ≃ₜ* A,
      (∀ x, ICv.coord (u x).val = run e f x.val) ∧
      (∀ y, ICv.coord (u.symm y).val = run e b y.val) ∧
      (∀ (x : H) (v : localGroup e hH), v.val = ICv.mp e x.val → (u v).val = ICv.mp e (t x).val) := by
  obtain ⟨w,fw,bw,nat⟩ := continuousExtend e hH hQ t f b hf hb
  let i : localGroup e hH → group e hH := fun x => ⟨x.val,x.property.1⟩
  let j : A → group e hQ := fun y =>
    ⟨y.val,(pointGood e hq _).mpr ((ha _).mp y.property).1⟩
  have equiv (x : group e hH) : x.val ∈ localGroup e hH ↔ (w x).val ∈ A := by
    have gy := (pointGood e hq _).mp (w x).property
    have gi := (pointGood e hq _).mp (show Point e Q (w x).val⁻¹ from (w x)⁻¹.property)
    have rev := bw (w x)
    rw [w.symm_apply_apply] at rev
    have ht := localIff p ho hH hQ hq hc t f b hf hb sf sb hs e x.val (w x).val
      x.property (w x).property gy gi (fw x) rev
    exact ⟨fun z => (ha _).mpr ⟨gy,(ht.mp z.2).1⟩,
      fun z => ⟨x.property,ht.mpr ⟨((ha _).mp z).2,((ha _).mp (A.inv_mem z)).2⟩⟩⟩
  let l : localGroup e hH → A := fun x => ⟨_,(equiv (i x)).mp x.property⟩
  let r : A → localGroup e hH := fun y =>
    ⟨_,(equiv (w.symm (j y))).mpr (by rw [w.apply_symm_apply];exact y.property)⟩
  have li (x) : r (l x) = x := Subtype.ext (congrArg (fun z : group e hH => z.val) (w.symm_apply_apply (i x)))
  have ri (y) : l (r y) = y := Subtype.ext (congrArg (fun z : group e hQ => z.val) (w.apply_symm_apply (j y)))
  have mul (x y) : l (x*y) = l x * l y :=
    Subtype.ext (congrArg (fun z : group e hQ => z.val) (map_mul w (i x) (i y)))
  let u : localGroup e hH ≃* A :=
    { toFun := l, invFun := r, left_inv := li, right_inv := ri, map_mul' := mul }
  have a (x) : ICv.coord (u x).val = run e f x.val := fw (i x)
  have z (y) : ICv.coord (u.symm y).val = run e b y.val := bw (j y)
  exact ⟨⟨u,polyContinuous e f u a,polyContinuous e b u.symm z⟩,a,z,fun x v => nat x (i v)⟩
#print axioms localEquiv
end LiuGlobalTransfer.Form
