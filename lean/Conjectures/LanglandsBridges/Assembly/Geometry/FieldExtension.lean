import Conjectures.LanglandsBridges.Assembly.Geometry.ProperRoot
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {Y : Scheme.{0}} [IsIntegral Y]

theorem polynomial_square {K R σ : Type} [Field K] [IsAlgClosed K] [CommRing R]
    (e : R ≃+* MvPolynomial σ K) (u : R) (hu : IsUnit u) : ∃ x : R, x^2 = u := by
  obtain ⟨r,_,hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (hu.map e)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq r (n := 2) (by decide)
  refine ⟨e.symm (MvPolynomial.C x),e.injective ?_⟩
  rw [map_pow,RingEquiv.apply_symm_apply,← map_pow,hx,hr]

theorem meet_ne (A B : Y.Opens) [ha : Nonempty A] [hb : Nonempty B] :
    Nonempty (A ⊓ B : Y.Opens) :=
  ⟨⟨genericPoint Y, ((genericPoint_spec Y).mem_open_set_iff A.isOpen).mpr (by simpa using ha),
    ((genericPoint_spec Y).mem_open_set_iff B.isOpen).mpr (by simpa using hb)⟩⟩

omit [IsIntegral Y] in
theorem empty_eq (A : Y.Opens) (h : ¬Nonempty A) (x y : Γ(Y,A)) : x = y := by
  have he : A = ⊥ := SetLike.ext' (Set.eq_empty_of_forall_notMem fun a ha => h ⟨⟨a,ha⟩⟩)
  exact (CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty he)).elim x y

abbrev gen (A : Y.Opens) [Nonempty A] := (Y.germToFunctionField A).hom

theorem gen_res {A B : Y.Opens} [Nonempty A] [Nonempty B] (l : A ≤ B) (x : Γ(Y,B)) :
    gen A (restr (Y := Y) l x) = gen B x :=
  Y.presheaf.germ_res_apply (homOfLE l) (genericPoint Y)
    (((genericPoint_spec Y).mem_open_set_iff A.isOpen).mpr (by simpa using ‹Nonempty A›)) x

end LiuRoot
end
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {Y : Scheme.{0}} [IsIntegral Y]

theorem normal_open (A : Y.Opens) [Nonempty A]
    (hn : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (u : Γ(Y,A)) (q : Y.functionField) (h : q^2 = gen A u) :
    ∃ v : Γ(Y,A), v^2 = u ∧ gen A v = q := by
  have ex (x : A) : ∃ B : Y.Opens, B ≤ A ∧ x.val ∈ B ∧
      ∃ hB : Nonempty B, ∃ s : Γ(Y,B), @gen Y _ B hB s = q := by
    have hi : _root_.IsIntegral (Y.presheaf.stalk x.val) (q^2) := by
      rw [h]
      exact (Y.algebraMap_germ_eq_germToFunctionField x.property u) ▸
        (isIntegral_algebraMap (R := Y.presheaf.stalk x.val) (A := Y.functionField)
          (x := Y.presheaf.germ A x.val x.property u))
    have := hn x.val
    obtain ⟨v,hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hi
    obtain ⟨B,l,hx,s,e⟩ := Y.presheaf.exists_le_germ_eq v x.property
    have hb : Nonempty B := ⟨⟨x.val,hx⟩⟩
    refine ⟨B,l,hx,hb,s,?_⟩
    exact (Y.algebraMap_germ_eq_germToFunctionField hx s).symm.trans
      ((congrArg (algebraMap (Y.presheaf.stalk x.val) Y.functionField) e).trans hv)
  choose B l hx hb s hs using ex
  have cover : A ≤ iSup B := by
    intro x h
    exact (le_iSup B (⟨x,h⟩ : A) : B _ ≤ iSup B) (hx ⟨x,h⟩)
  have hc : TopCat.Presheaf.IsCompatible Y.presheaf B s := by
    intro i j
    have hi := hb i
    have hj := hb j
    have hij : Nonempty (B i ⊓ B j : Y.Opens) := meet_ne (B i) (B j)
    apply Y.germToFunctionField_injective (B i ⊓ B j)
    exact (gen_res (Y := Y) (A := B i ⊓ B j) inf_le_left (s i)).trans
      ((hs i).trans ((hs j).symm.trans
        (gen_res (Y := Y) (A := B i ⊓ B j) inf_le_right (s j)).symm))
  obtain ⟨v,hv,_⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf B A
    (fun i => homOfLE (l i)) cover s hc
  obtain ⟨i⟩ := ‹Nonempty A›
  have hi := hb i
  have e := (gen_res (Y := Y) (l i) v).symm.trans ((congrArg (gen (B i)) (hv i)).trans (hs i))
  refine ⟨v,Y.germToFunctionField_injective A ?_,e⟩
  change gen A (v^2) = gen A u
  rw [map_pow,e,h]
end LiuRoot
end
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {Y X : Scheme.{0}} [IsIntegral Y] {I : Type} {U : I → X.Opens}
variable (D : Square U) (p : Y ⟶ X)
abbrev gp (A : X.Opens) [Nonempty (p ⁻¹ᵁ A)] :=
  (gen (p ⁻¹ᵁ A)).comp (p.app A).hom

theorem gp_res {A B : X.Opens} [Nonempty (p ⁻¹ᵁ A)] [Nonempty (p ⁻¹ᵁ B)]
    (l : A ≤ B) (x : Γ(X,B)) : gp p A (restr (Y := X) l x) = gp p B x := by
  change gen (p ⁻¹ᵁ A) (p.app A _) = gen (p ⁻¹ᵁ B) (p.app B x)
  rw [← natural p l x, gen_res]

local instance ne_inf {A B : X.Opens} [Nonempty (p ⁻¹ᵁ A)] [Nonempty (p ⁻¹ᵁ B)] :
    Nonempty (p ⁻¹ᵁ (A ⊓ B)) := meet_ne (p ⁻¹ᵁ A) (p ⁻¹ᵁ B)

theorem gen_sq (i j : I) [Nonempty (p ⁻¹ᵁ U i)] [Nonempty (p ⁻¹ᵁ U j)] :
    gp p (U i) (D.a i) = gp p (U i ⊓ U j) (D.d i j)^2 * gp p (U j) (D.a j) := by
  have he := congrArg (gp p (U i ⊓ U j)) (D.transition i j).2
  rw [map_mul,map_pow] at he
  exact (gp_res p (A := U i ⊓ U j) inf_le_left (D.a i)).symm.trans
    (he.trans (congrArg (_ * ·) (gp_res p (A := U i ⊓ U j) inf_le_right (D.a j))))

theorem gen_cocycle (i j k : I) [Nonempty (p ⁻¹ᵁ U i)] [Nonempty (p ⁻¹ᵁ U j)]
    [Nonempty (p ⁻¹ᵁ U k)] :
    gp p (U i ⊓ U j) (D.d i j) * gp p (U j ⊓ U k) (D.d j k) =
    gp p (U i ⊓ U k) (D.d i k) := by
  let V := (U i ⊓ U j) ⊓ (U j ⊓ U k)
  have h : V ≤ U i ⊓ U k := inf_le_inf (inf_le_left) (inf_le_right)
  have e := congrArg (gp p V) (D.cocycle i j k V inf_le_left inf_le_right h)
  rw [map_mul] at e
  rw [← gp_res p (A := V) inf_le_left (D.d i j), ← gp_res p (A := V) inf_le_right (D.d j k),
    ← gp_res p h (D.d i k)]
  exact e
end LiuRoot
end
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {Y X : Scheme.{0}} [IsIntegral Y] {I : Type} {U : I → X.Opens}
variable (D : Square U) (p : Y ⟶ X)
attribute [local instance] ne_inf

theorem generic_frame
    (normal : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (k : I) [Nonempty (p ⁻¹ᵁ U k)] (r : Y.functionField)
    (hr : r^2 = gp p (U k) (D.a k)) : TrivialFrame D p := by
  have ex (i : I) : ∃ v : Γ(Y,p ⁻¹ᵁ U i), v^2 = p.app _ (D.a i) ∧
      ∀ [hi : Nonempty (p ⁻¹ᵁ U i)], gen (p ⁻¹ᵁ U i) v =
        gp p (U i ⊓ U k) (D.d i k) * r := by
    by_cases hi : Nonempty (p ⁻¹ᵁ U i)
    · obtain ⟨v,hv,e⟩ := normal_open (p ⁻¹ᵁ U i) normal (p.app _ (D.a i))
        (gp p (U i ⊓ U k) (D.d i k) * r) (by
          rw [mul_pow,hr]
          exact (gen_sq D p i k).symm)
      exact ⟨v,hv,fun [_] => e⟩
    · exact ⟨1,empty_eq _ hi _ _,by intro hn; exact (hi hn).elim⟩
  choose v hv he using ex
  refine ⟨v,fun i => ?_,?_⟩
  · apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [hv]
    exact (D.units i).2.map (p.app _).hom
  intro i j
  by_cases h : Nonempty (p ⁻¹ᵁ (U i ⊓ U j))
  · have hi : Nonempty (p ⁻¹ᵁ U i) := h.elim fun x => ⟨⟨x.val,x.property.1⟩⟩
    have hj : Nonempty (p ⁻¹ᵁ U j) := h.elim fun x => ⟨⟨x.val,x.property.2⟩⟩
    apply Y.germToFunctionField_injective (p ⁻¹ᵁ (U i ⊓ U j))
    let l : p ⁻¹ᵁ (U i ⊓ U j) ≤ p ⁻¹ᵁ U i := fun _ e => e.1
    let m : p ⁻¹ᵁ (U i ⊓ U j) ≤ p ⁻¹ᵁ U j := fun _ e => e.2
    change gen (p ⁻¹ᵁ (U i ⊓ U j)) (restr (Y := Y) l (v i)) =
      gen (p ⁻¹ᵁ (U i ⊓ U j)) (p.app _ (D.d i j) * restr (Y := Y) m (v j))
    rw [map_mul,gen_res l,gen_res m,he i,he j,← mul_assoc,← gen_cocycle D p i j k]
    rfl
  · exact empty_eq _ h _ _
end LiuRoot
end
