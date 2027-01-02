import Conjectures.LanglandsBridges.Assembly.LiuV4.FormGroup
namespace LiuGlobalTransfer.Form
open ICv MvPolynomial
set_option maxHeartbeats 4000000
variable {I J B E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field B] [IsAlgClosed B] [Field E]
  {H : Subgroup (G I B)} {Q : Subgroup (G J B)}


theorem extend (ι : B →+* E) (hG : ClosedModel H) (hH : ClosedModel Q)
    (e : H ≃* Q) (f : Code I J B) (b : Code J I B) (hf : Realizes f e) (hb : Realizes b e.symm)
    (U : Subgroup (G I E)) (V : Subgroup (G J E))
    (hU : ∀ x, x ∈ U ↔ Point ι H x) (hV : ∀ y, y ∈ V ↔ Point ι Q y) :
    ∃ t : U ≃* V,
      (∀ x, coord (t x).val = run ι f x.val) ∧
      (∀ y, coord (t.symm y).val = run ι b y.val) ∧
      (∀ (x : H) (u : U), u.val = mp ι x.val → (t u).val = mp ι (e x).val) := by
  have forth (x : U) : ∃ y : V, coord y.val = run ι f x.val := by
    obtain ⟨y,hy,he⟩ := image ι hG e f hf ((hU _).mp x.property)
    exact ⟨⟨y,(hV _).mpr hy⟩,he⟩
  have back (y : V) : ∃ x : U, coord x.val = run ι b y.val := by
    obtain ⟨x,hx,he⟩ := image ι hH e.symm b hb ((hV _).mp y.property)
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
  refine ⟨t,hl,hr,?_⟩
  intro x u hu
  apply ci
  change coord (l u).val = _
  rw [hl,hu,baseMap ι e f hf x]

variable [TopologicalSpace E] [IsTopologicalDivisionRing E]
omit [IsAlgClosed B] in
theorem polyContinuous (ι : B →+* E) {A : Subgroup (G I E)} {D : Subgroup (G J E)}
    (f : Code I J B) (u : A → D) (hu : ∀ x, ICv.coord (u x).val = run ι f x.val) :
    Continuous u := by
  have h : Continuous (fun x : A => ICv.coord x.val) := by
    apply continuous_pi
    intro i
    unfold ICv.coord
    split
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
    · exact (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_elem _ _
  have hc (i : ICv.Z J) : Continuous (fun x : A => ICv.coord (u x).val i) := by
    simp_rw [hu,run,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq_eval_map]
    exact (MvPolynomial.continuous_eval _).comp h
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  exact ⟨continuous_matrix fun i j => hc (true,i,j),continuous_matrix fun i j => hc (false,i,j)⟩

theorem continuousExtend (ι : B →+* E) (hG : ClosedModel H) (hH : ClosedModel Q)
    (e : H ≃* Q) (f : Code I J B) (b : Code J I B) (hf : Realizes f e) (hb : Realizes b e.symm) :
    ∃ t : group ι hG ≃ₜ* group ι hH,
      (∀ x, coord (t x).val = run ι f x.val) ∧
      (∀ y, coord (t.symm y).val = run ι b y.val) ∧
      (∀ (x : H) (u : group ι hG), u.val = mp ι x.val → (t u).val = mp ι (e x).val) := by
  obtain ⟨t,a,c,v⟩ := extend ι hG hH e f b hf hb (group ι hG) (group ι hH)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  exact ⟨⟨t,polyContinuous ι f t a,polyContinuous ι b t.symm c⟩,a,c,v⟩
#print axioms continuousExtend
end LiuGlobalTransfer.Form
