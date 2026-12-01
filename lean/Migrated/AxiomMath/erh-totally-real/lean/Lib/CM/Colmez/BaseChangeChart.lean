import Lib.Shimura.AbelianScheme.TangentCoordinates

/-!
# Charts at the origin under base change

Let `A'` be the base change of a commutative group scheme `A` over `S` along `b : S' ⟶ S`
(`New.IsGroupBaseChange b p`, `p : A' ⟶ A`). A point `y'` of `A'` over `u : T ⟶ S'` gives the
point `y' ≫ p` of `A` over `u ≫ b` (`New.pushPoint`); this is additive and commutes
with the action of a ring `O`.

For functions `z i` on an open `V` of `A`, let `z' i` be their pull-backs to `p ⁻¹ V`. Then:

* the coordinates of a point of `A'` in `z'` are the coordinates of its image in `z`
  (`New.IsGroupBaseChange.tangentCoords_pull`);
* a point of `A'` vanishes modulo a square-zero ideal if and only if its image does
  (`New.IsGroupBaseChange.isInfinitesimal_push_iff`);
* if `z` are étale coordinates of `A` over `S`, then `z'` are étale coordinates of `A'` over `S'`
  (`New.IsEtaleChart.baseChange`);
* if `z` is a chart at the origin of `A` over `s' ≫ b` in which `O` acts by matrices `m`, then
  `z'` is a chart at the origin of `A'` over `s'` with the same matrices
  (`New.IsLieChart.baseChange`); a chart over `s` is a chart over every point above `s`
  (`New.IsLieChart.comp_base`), so a chart of `A` at a point `s` gives a chart of `A'` at every
  point `s'` above `s` (`New.IsLieChart.baseChange_of_comp`).
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry CommRingCat Over

variable {S S' : Scheme.{0}} {b : S' ⟶ S} {O : Type} [Ring O] {A' : Over S'} {A : Over S}
  [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A}

/-- The image in `A` of a point of the base change `A'`: for `y'` over `u : T ⟶ S'`, the point
`y' ≫ p` of `A` over `w = u ≫ b`. -/
def pushPoint (p : (Over.map b).obj A' ⟶ A) {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S}
    (hw : u ≫ b = w) (y' : Over.mk u ⟶ A') : Over.mk w ⟶ A :=
  homMk (y'.left ≫ p.left) (by
    have h1 : p.left ≫ A.hom = A'.hom ≫ b := Over.w p
    have h2 : y'.left ≫ A'.hom = u := Over.w y'
    change (y'.left ≫ p.left) ≫ A.hom = w
    rw [Category.assoc, h1, ← Category.assoc, h2, hw])

omit [AddObj A'] [AddObj A] [ModuleObj O A'] [ModuleObj O A] in
@[simp]
lemma pushPoint_left {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w)
    (y' : Over.mk u ⟶ A') : (pushPoint p hw y').left = y'.left ≫ p.left := rfl

omit [AddObj A'] [AddObj A] [ModuleObj O A'] [ModuleObj O A] in
lemma push_eq {T : Scheme.{0}} {u : T ⟶ S'} (y' : Over.mk u ⟶ A') :
    pushPoint p rfl y' = (Over.map b).map y' ≫ p := by
  ext
  simp [pushPoint]

/-- The pull-back to `p ⁻¹ V` of functions on an open `V` of `A`. -/
abbrev pullChart (p : (Over.map b).obj A' ⟶ A) {ι : Type} {V : A.left.Opens}
    (z : ι → Γ(A.left, V)) : ι → Γ(A'.left, p.left ⁻¹ᵁ V) :=
  fun i ↦ p.left.app V (z i)

omit [Ring O] [AddObj A'] [AddObj A] [ModuleObj O A'] [ModuleObj O A] in
/-- The value of a pulled-back function at a point of `A'` is the value of the function at the
image of the point. -/
lemma ofSection_pull {V : A.left.Opens} (s : Γ(A.left, V)) (C : CommRingCat)
    (x : Spec C ⟶ A'.left) :
    PointFn.ofSection (p.left.app V s) C x = PointFn.ofSection s C (x ≫ p.left) := by
  by_cases hx : LandsIn x (p.left ⁻¹ᵁ V)
  · rw [Scheme.Hom.app_eq_appLE]
    exact PointFn.ofSection_appLE p.left le_rfl s hx
  · rw [PointFn.ofSection_eq_zero hx, PointFn.ofSection_eq_zero (t := x ≫ p.left) (U := V) hx]

namespace IsGroupBaseChange

variable (h : IsGroupBaseChange (A := A) (B := A') b p)
include h

lemma push_add {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w) (y' x' : Over.mk u ⟶ A') :
    pushPoint p hw (y' + x') = pushPoint p hw y' + pushPoint p hw x' := by
  subst hw
  rw [push_eq, push_eq, push_eq]
  exact (h.linear (U := Over.mk u)).map_add y' x'

lemma push_smul {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w) (a : O)
    (y' : Over.mk u ⟶ A') : pushPoint p hw (a • y') = a • pushPoint p hw y' := by
  subst hw
  rw [push_eq, push_eq]
  exact (h.linear (U := Over.mk u)).map_smul a y'

lemma push_zero {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w) :
    pushPoint p hw (0 : Over.mk u ⟶ A') = 0 := by
  have h0 := h.push_add hw (0 : Over.mk u ⟶ A') 0
  rw [add_zero] at h0
  exact left_eq_add.mp h0

/-- A point of `A` over `u ≫ b` is the image of exactly one point of `A'` over `u`. -/
lemma existsUnique_push_eq {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w)
    (y : Over.mk w ⟶ A) : ∃! y' : Over.mk u ⟶ A', pushPoint p hw y' = y := by
  have hy : y.left ≫ A.hom = u ≫ b := (Over.w y).trans hw.symm
  refine ⟨homMk (h.isPullback.lift y.left u hy) (h.isPullback.lift_snd _ _ _), ?_, ?_⟩
  · ext
    exact h.isPullback.lift_fst _ _ _
  · intro y'' hy''
    ext
    exact h.isPullback.hom_ext
      ((congrArg CommaMorphism.left hy'').trans (h.isPullback.lift_fst _ _ _).symm)
      ((Over.w y'').trans (h.isPullback.lift_snd _ _ _).symm)

/-- The additive bijection from the points of the base change `A'` over `u` to the points of
`A` over `u ≫ b`. -/
def pushAddEquiv {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w) :
    (Over.mk u ⟶ A') ≃+ (Over.mk w ⟶ A) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (pushPoint p hw) (h.push_add hw))
    ⟨fun _ y₂ h12 ↦ (h.existsUnique_push_eq hw (pushPoint p hw y₂)).unique h12 rfl,
      fun y ↦ (h.existsUnique_push_eq hw y).exists⟩

@[simp]
lemma pushAddEquiv_apply {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w)
    (y' : Over.mk u ⟶ A') : h.pushAddEquiv hw y' = pushPoint p hw y' := rfl

lemma pushPoint_pushAddEquiv_symm {T : Scheme.{0}} {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w)
    (y : Over.mk w ⟶ A) : pushPoint p hw ((h.pushAddEquiv hw).symm y) = y :=
  (h.pushAddEquiv hw).apply_symm_apply y

variable {ι : Type} {V : A.left.Opens} (z : ι → Γ(A.left, V))

/-- **The coordinates of a point of the base change** in the pulled-back functions are the
coordinates of its image. -/
lemma tangentCoords_pull {C : CommRingCat} {u : Spec C ⟶ S'} {w : Spec C ⟶ S} (hw : u ≫ b = w)
    (y' : Over.mk u ⟶ A') :
    tangentCoords (pullChart p z) y' = tangentCoords z (pushPoint p hw y') := by
  funext i
  simp only [tangentCoords]
  rw [ofSection_pull (p := p) (z i), ofSection_pull (p := p) (z i), ← h.push_zero hw]
  rfl

/-- A point of the base change vanishes modulo a square-zero ideal if and only if its image
does. -/
lemma isInfinitesimal_push_iff {C C' : CommRingCat} (ψ : C ⟶ C') {u : Spec C ⟶ S'}
    {w : Spec C ⟶ S} (hw : u ≫ b = w) (y' : Over.mk u ⟶ A') :
    IsInfinitesimal ψ (pushPoint p hw y') ↔ IsInfinitesimal ψ y' := by
  have hw' : (Spec.map ψ ≫ u) ≫ b = Spec.map ψ ≫ w := by rw [Category.assoc, hw]
  have key : (homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ w) ⟶ Over.mk w) ≫ pushPoint p hw y' =
      pushPoint p hw' ((homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ u) ⟶ Over.mk u) ≫ y') := by
    ext
    simp [pushPoint]
  unfold IsInfinitesimal
  rw [key]
  constructor
  · intro h0
    exact (h.existsUnique_push_eq hw' 0).unique h0 (h.push_zero hw')
  · intro h0
    rw [h0, h.push_zero hw']

end IsGroupBaseChange

/-- **Étale coordinates pull back to étale coordinates.** -/
theorem IsEtaleChart.baseChange (h : IsGroupBaseChange (A := A) (B := A') b p) {ι : Type}
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z) :
    IsEtaleChart A'.hom (p.left ⁻¹ᵁ V) (pullChart p z) := by
  intro C D ψ _ t x l hx hxt hl
  have hw : (Spec.map ψ ≫ t) ≫ b = Spec.map ψ ≫ t ≫ b := Category.assoc _ _ _
  have hxA : (x ≫ p.left) ≫ A.hom = Spec.map ψ ≫ t ≫ b := by
    have h1 : p.left ≫ A.hom = A'.hom ≫ b := Over.w p
    rw [Category.assoc, h1, ← Category.assoc, hxt, Category.assoc]
  have hlA : ψ ∘ l = (fun s ↦ PointFn.ofSection s D (x ≫ p.left)) ∘ z := by
    rw [hl]
    funext i
    exact ofSection_pull (z i) D x
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := hz (x ≫ p.left) l hx hxA hlA
  obtain ⟨y', hy', hy'u⟩ := h.existsUnique_push_eq (u := t) rfl (y : Over.mk (t ≫ b) ⟶ A)
  have hleft : y'.left ≫ p.left = y.left := congrArg CommaMorphism.left hy'
  refine ⟨y', ⟨?_, ?_⟩, ?_⟩
  · refine h.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hleft, hy1]
    · have h2 : y'.left ≫ A'.hom = t := Over.w y'
      rw [Category.assoc, h2, hxt]
  · rw [← hy2]
    funext i
    change PointFn.ofSection (p.left.app V (z i)) C y'.left = PointFn.ofSection (z i) C y.left
    rw [ofSection_pull, hleft]
  · intro y'' ⟨hy''1, hy''2⟩
    refine hy'u y'' (hyu (pushPoint p rfl y'') ⟨?_, ?_⟩)
    · change Spec.map ψ ≫ y''.left ≫ p.left = x ≫ p.left
      rw [← Category.assoc, hy''1]
    · rw [← hy''2]
      funext i
      change PointFn.ofSection (z i) C (y''.left ≫ p.left) =
        PointFn.ofSection (p.left.app V (z i)) C y''.left
      rw [ofSection_pull]

/-- **A chart at the origin pulls back to a chart at the origin**, with the same matrices for
the action of `O`. -/
theorem IsLieChart.baseChange (h : IsGroupBaseChange (A := A) (B := A') b p) {ι : Type}
    [Fintype ι] [DecidableEq ι] {B : CommRingCat} {s' : Spec B ⟶ S'} {V : A.left.Opens}
    {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι B} (hz : IsLieChart A (s' ≫ b) V z m) :
    IsLieChart A' s' (p.left ⁻¹ᵁ V) (pullChart p z) m := by
  refine ⟨IsEtaleChart.baseChange h hz.isEtaleChart, fun C φ t ht ↦ ?_⟩
  have htA : Spec.map φ ≫ s' ≫ b = t ≫ b := by rw [← ht, Category.assoc]
  refine ⟨?_, fun D ψ _ y hy ↦ ⟨fun a ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have h0 := hz.zero_landsIn htA
    rw [← h.push_zero rfl] at h0
    exact h0
  · have hyA := (h.isInfinitesimal_push_iff ψ rfl y).mpr hy
    rw [h.tangentCoords_pull z rfl, h.tangentCoords_pull z rfl, h.push_smul rfl]
    exact hz.tangentCoords_smul htA hyA a
  · have hyA := (h.isInfinitesimal_push_iff ψ rfl y).mpr hy
    have hxA := (h.isInfinitesimal_push_iff ψ rfl x).mpr hx
    rw [h.tangentCoords_pull z rfl, h.tangentCoords_pull z rfl, h.tangentCoords_pull z rfl,
      h.push_add rfl]
    exact hz.tangentCoords_add htA hyA hxA

omit [AddObj A'] [ModuleObj O A'] in
/-- **A chart at the origin over `s` is a chart at the origin over every point above `s`**:
for `χ : B ⟶ B'`, over `Spec χ ≫ s`, with the matrices `χ (m a)`. -/
theorem IsLieChart.comp_base {ι : Type} [Fintype ι] [DecidableEq ι] {B B' : CommRingCat}
    {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι B}
    (hz : IsLieChart A s V z m) (χ : B ⟶ B') :
    IsLieChart A (Spec.map χ ≫ s) V z (fun a ↦ (m a).map χ) := by
  refine ⟨hz.isEtaleChart, fun C φ t ht ↦ ?_⟩
  have ht' : Spec.map (χ ≫ φ) ≫ s = t := by rw [Spec.map_comp, Category.assoc, ht]
  refine ⟨hz.zero_landsIn ht', fun D ψ _ y hy ↦ ⟨fun a ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have h1 := hz.tangentCoords_smul ht' hy a
    rw [h1]
    congr 1
  · exact hz.tangentCoords_add ht' hy hx

/-- **A chart at the origin of `A` over `s` pulls back to a chart at the origin of the base
change `A'`** over any point `s'` of `S'` above `s`, with the matrices carried along. -/
theorem IsLieChart.baseChange_of_comp (h : IsGroupBaseChange (A := A) (B := A') b p) {ι : Type}
    [Fintype ι] [DecidableEq ι] {B B' : CommRingCat} {s : Spec B ⟶ S} {s' : Spec B' ⟶ S'}
    (χ : B ⟶ B') (hs : s' ≫ b = Spec.map χ ≫ s) {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (hz : IsLieChart A s V z m) :
    IsLieChart A' s' (p.left ⁻¹ᵁ V) (pullChart p z) (fun a ↦ (m a).map χ) :=
  IsLieChart.baseChange h (hs ▸ hz.comp_base χ)

end New
