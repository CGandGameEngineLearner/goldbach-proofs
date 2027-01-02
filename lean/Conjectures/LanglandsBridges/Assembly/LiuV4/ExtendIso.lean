import Conjectures.LanglandsBridges.Assembly.LiuV4.BaseChange
namespace LiuGlobalTransfer.Extension
open ICv MvPolynomial
set_option maxHeartbeats 3000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {S : Set (MvPolynomial (Z I) ℤ)} {T : Set (MvPolynomial (Z J) ℤ)}
  {G₀ : Subgroup (G I B)} {H₀ : Subgroup (G J B)}
variable {F : Type} [Field F]

variable {G₁ : Subgroup (G I (AlgebraicClosure F))} {H₁ : Subgroup (G J (AlgebraicClosure F))}

theorem extend (ι : AlgebraicClosure F →+* E)
    (hG : ∀ g, g∈G₁ ↔ good S g) (hH : ∀ g, g∈H₁ ↔ good T g)
    (e : G₁ ≃* H₁) (f : Pol I J) (b : Pol J I)
    (hf : ∀ x : G₁, applyP f x.val = coord (e x).val)
    (hb : ∀ y : H₁, applyP b y.val = coord (e.symm y).val)
    (U : Subgroup (G I E)) (V : Subgroup (G J E))
    (hU : ∀ g, g∈U ↔ good S g) (hV : ∀ g, g∈V ↔ good T g) :
    ∃ t : U ≃* V,
      (∀ x, coord (t x).val = applyP f x.val) ∧
      (∀ y, coord (t.symm y).val = applyP b y.val) ∧
      (∀ (x : U) (O : Subring E), (∀ i, coord x.val i ∈ O) ↔ ∀ j, coord (t x).val j ∈ O) ∧
      (∀ (x : G₁) (u : U), u.val = mp ι x.val → (t u).val = mp ι (e x).val) := by
  have forth (x : U) : ∃ y : V, coord y.val = applyP f x.val := by
    obtain ⟨y,hy,he⟩ := image ι hG hH e f hf ((hU _).mp x.property)
    exact ⟨⟨y,(hV _).mpr hy⟩,he⟩
  have back (y : V) : ∃ x : U, coord x.val = applyP b y.val := by
    obtain ⟨x,hx,he⟩ := image ι hH hG e.symm b hb ((hV _).mp y.property)
    exact ⟨⟨x,(hU _).mpr hx⟩,he⟩
  choose l hl using forth
  choose r hr using back
  have ci {K : Type} [Fintype K] [DecidableEq K] : Function.Injective (coord (I := K) (R := E)) :=
    fun _ _ h => Units.ext (Matrix.ext fun i j => congrFun h (true,i,j))
  have li : Function.LeftInverse r l := by
    intro x
    exact Subtype.ext (ci ((hr _).trans (cancel ι hG e f b hf hb ((hU _).mp x.property) (hl x))))
  have ri : Function.RightInverse r l := by
    intro y
    exact Subtype.ext (ci ((hl _).trans (cancel ι hH e.symm b f hb hf ((hV _).mp y.property) (hr y))))
  have hm (x y : U) : l (x*y) = l x * l y := by
    apply Subtype.ext
    apply Units.ext
    rw [← EnvB.matT,hl]
    exact mul ι hG e f hf ((hU _).mp x.property) ((hU _).mp y.property) (hl _) (hl _)
  let t : U ≃* V := { toFun := l, invFun := r, left_inv := li, right_inv := ri, map_mul' := hm }
  refine ⟨t,hl,hr,?_,?_⟩
  · exact (compareCoordinates (fun x : U => coord x.val) (fun y : V => coord y.val) t
      (fun i => ⟨f i,fun x => congrFun (hl x) i⟩)
      (fun j => ⟨b j,fun y => congrFun (hr y) j⟩)).1
  · intro x u hu
    apply ci
    change coord (l u).val = _
    rw [hl,hu]
    funext i
    change ev _ _ = _
    rw [← evmap]
    change ι (applyP f x.val i) = _
    rw [hf]
    rcases i with ⟨c,i,j⟩
    cases c <;> rfl
#print axioms extend
end LiuGlobalTransfer.Extension
