-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoTangentB in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 46240d23db188a0037ec8c64fbc074c087d348ad.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoTangentA

/- SPDX-License-Identifier: Apache-2.0
   Matrix sections adapted from Goldbach Conjectures.GeneralizedRamanujan,
   including FullLeviBySimpleRoots. Adelic sections and unrelated imports omitted. -/
/- Matrix source: Infinitesimal.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}

/- Finiteness of the component relation. The induction on vanishing
   ideals follows PI.SS.finite_of_discrete. -/
theorem component_image {Y : Type} (D : Subgroup (MatGroup n K)) (f : MatGroup n K → Y)
    (hf : ∀ x ∈ D, ∀ y ∈ D, x⁻¹*y ∈ partGroup D → f x = f y) :
    (f '' (D : Set (MatGroup n K))).Finite := by
  have aux (I : Ideal (Reg n K)) : ∀ S : Set (MatGroup n K), S ⊆ D → van S = I →
      (f '' S).Finite := by
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro S hs e
      subst I
      by_cases hi : Irr S
      · apply Set.Subsingleton.finite
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        apply hf x (hs hx) y (hs hy)
        refine ⟨_,irr_translate hi x⁻¹ 1,?_,⟨x,hx,by simp⟩,⟨y,hy,mul_one _⟩⟩
        rintro _ ⟨z,hz,rfl⟩
        exact D.mul_mem (D.mul_mem (D.inv_mem (hs hx)) (hs hz)) D.one_mem
      have cut (p : Reg n K) (h : ∃ x ∈ S, eval (entriesInv x) p ≠ 0) :
          (f '' {x ∈ S | eval (entriesInv x) p = 0}).Finite := by
        refine ih (van {x ∈ S | eval (entriesInv x) p = 0}) ?_ _ (fun _ hx => hs hx.1) rfl
        refine lt_of_le_of_ne (fun q hq => mem_van.mpr fun x hx => mem_van.mp hq x hx.1) ?_
        obtain ⟨x,hx,hn⟩ := h
        intro e
        apply hn
        apply mem_van.mp _ x hx
        rw [e]
        exact mem_van.mpr fun _ hh => hh.2
      unfold Irr at hi
      push Not at hi
      obtain ⟨p,q,hp,hq,hpq⟩ := hi
      apply ((cut p hp).union (cut q hq)).subset
      rintro _ ⟨x,hx,rfl⟩
      by_cases he : eval (entriesInv x) p = 0
      · exact Or.inl ⟨x,⟨hx,he⟩,rfl⟩
      exact Or.inr ⟨x,⟨hx,hpq x hx he⟩,rfl⟩
  exact aux _ _ (Set.Subset.refl _) rfl

theorem uniform_power_part (D : Subgroup (MatGroup n K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ D, x^m ∈ partGroup D := by
  let f : MatGroup n K → MatGroup n K ⧸ partGroup D := QuotientGroup.mk
  have h := component_image D f (fun _ _ _ _ h => QuotientGroup.eq.mpr h)
  let I := f '' (D : Set (MatGroup n K))
  let _ : Fintype I := h.fintype
  let N := Fintype.card I
  refine ⟨N.factorial, Nat.factorial_pos _, ?_⟩
  intro x hx
  let q : Fin (N+1) → I := fun k => ⟨_, x^k.val, D.pow_mem hx _,rfl⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt q
    (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
  have rep (i j : Fin (N+1)) (hij : i < j) (he : q i = q j) : x^N.factorial ∈ partGroup D := by
    have eq : f (x^i.val) = f (x^j.val) := congrArg Subtype.val he
    have e : (x^i.val)⁻¹*x^j.val ∈ partGroup D := QuotientGroup.eq.mp eq
    have hlt : i.val < j.val := hij
    rw [show x^j.val = x^i.val * x^(j.val-i.val) by
      rw [← pow_add, Nat.add_sub_of_le hlt.le],inv_mul_cancel_left] at e
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (show 0 < j.val - i.val by omega)
      (show j.val-i.val ≤ N by omega)
    rw [hb,pow_mul]
    exact (partGroup D).pow_mem e _
  rcases lt_or_gt_of_ne hij with l | l
  · exact rep i j l he
  · exact rep j i l he.symm

theorem split_part [IsAlgClosed K] (D : Subgroup (MatGroup n K))
    (s : SplitPoints r K →* MatGroup n K) (hs : s.range ≤ D) :
    s.range ≤ partGroup D := by
  obtain ⟨m,hm,h⟩ := uniform_power_part D
  rintro _ ⟨t,rfl⟩
  have roots (i : Fin r) : ∃ x : Kˣ, x^m = t i := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (t i : K) hm
    have hn : x ≠ 0 := by
      rintro rfl
      exact (t i).ne_zero (hx.symm.trans (zero_pow hm.ne'))
    exact ⟨Units.mk0 x hn, Units.ext hx⟩
  choose q hq using roots
  have ht : q^m = t := funext fun i => (Pi.pow_apply _ _ _).trans (hq i)
  rw [← ht,map_pow]
  exact h _ (hs ⟨_,rfl⟩)

theorem torus_irred [IsAlgClosed K] (T : TorusChart r G) : ZIrreducible T.t.range := by
  have he : partGroup T.t.range = T.t.range :=
    le_antisymm (part_subset _) (split_part _ T.t le_rfl)
  exact he ▸ (show ZIrreducible (partGroup T.t.range) from irr_part _)

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem torus_comm (T : TorusChart r G) {x y : MatGroup n K}
    (hx : x ∈ T.t.range) (hy : y ∈ T.t.range) : Commute x y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact (Commute.all u v).map T.t

omit [IsAlgClosed K] in
theorem torus_norm (T : TorusChart r G) {w : MatGroup n K} (hw : w ∈ G)
    (h : ∀ z ∈ T.t.range, w*z*w⁻¹ ∈ T.t.range) :
    w ∈ Subgroup.normalizer T.t.range := by
  intro z
  refine ⟨h z,fun hz => ?_⟩
  have hzg : z ∈ G := by
    simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem hw) (T.inside hz)) hw
  apply T.maximal _ hzg
  intro t
  apply (MulAut.conj w).injective
  rw [map_mul,map_mul]
  exact (torus_comm T hz (h _ ⟨t,rfl⟩)).eq

omit [IsAlgClosed K] in
theorem normalizer_of_regular (T : TorusChart r G) {w : MatGroup n K} (hw : w ∈ G)
    (t : SplitPoints r K) (ht : ∀ g ∈ G, g * T.t t = T.t t * g → g ∈ T.t.range)
    (h : w*T.t t*w⁻¹ ∈ T.t.range) :
    w ∈ Subgroup.normalizer T.t.range := by
  apply (Subgroup.inv_mem_iff _).mp
  apply torus_norm T (G.inv_mem hw)
  intro z hz
  have hzg := T.inside hz
  apply ht _ (G.mul_mem (G.mul_mem (G.inv_mem hw) hzg) (G.inv_mem (G.inv_mem hw)))
  apply (MulAut.conj w).injective
  rw [map_mul _ _ (T.t t), map_mul _ (T.t t) _]
  have e : MulAut.conj w (w⁻¹*z*w⁻¹⁻¹) = z := by simp [MulAut.conj_apply,mul_assoc]
  rw [e]
  exact (torus_comm T hz h).eq

/-- A T-fixed coset of a closed subgroup which contains the torus has a
normalizer representative. The subgroup itself need not be connected. -/
theorem fixed_lift (T : TorusChart r G) (D : Subgroup (MatGroup n K))
    (hc : ZClosed D) (hd : D ≤ G) (hb : T.t.range ≤ D)
    (g : MatGroup n K) (hg : g ∈ G) (h : ∀ t, g⁻¹*T.t t*g ∈ D) :
    ∃ w ∈ G, w ∈ Subgroup.normalizer T.t.range ∧ ∃ d ∈ D, w*d = g := by
  let U := partGroup D
  let s := (MulAut.conj g⁻¹).toMonoidHom.comp T.t
  have hs : s.range ≤ D := by
    rintro _ ⟨t,rfl⟩
    simpa only [s,MonoidHom.comp_apply,MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass,MulAut.conj_apply,inv_inv] using h t
  obtain ⟨t,ht⟩ := ST.reg_element T
  have hx : g⁻¹*T.t t*g ∈ U := by
    have hh := split_part D s hs (show s t ∈ s.range from ⟨t,rfl⟩)
    change g⁻¹*T.t t*g⁻¹⁻¹ ∈ U at hh
    rwa [inv_inv] at hh
  have hy : T.t t ∈ U := split_part D T.t hb ⟨t,rfl⟩
  have hG : U ≤ G := fun _ hu => hd (part_subset _ hu)
  have hx' := ST.torus_semisimple T ⟨_,hG hx⟩ ⟨⟨g,hg⟩,t,Subtype.ext (by
    change g*(g⁻¹*T.t t*g)*g⁻¹ = T.t t
    group)⟩
  have hy' := ST.torus_semisimple T ⟨_,hG hy⟩ ⟨1,t,by simp⟩
  obtain ⟨d,he⟩ := ST.commute_semisimple (H := U) (irr_part D) (part_closed D hc)
    ⟨_,hx⟩ ⟨_,hy⟩ hx' hy'
  have hdd := hG d.property
  let w := d.val * g⁻¹
  have hw : w ∈ G := G.mul_mem hdd (G.inv_mem hg)
  have hw' : w*T.t t*w⁻¹ ∈ T.t.range := by
    apply ht _ (G.mul_mem (G.mul_mem hw (T.inside ⟨t,rfl⟩)) (G.inv_mem hw))
    rw [show w*T.t t*w⁻¹ = d.val * (g⁻¹*T.t t*g) * d.val⁻¹ by dsimp only [w];group]
    exact he.eq
  exact ⟨w⁻¹,G.inv_mem hw,(Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem
    (normalizer_of_regular T hw t ht hw'),d.val,part_subset _ d.property,by dsimp only [w];group⟩

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {R : Type} [CommRing R] [Algebra K R]

/- Testing a square-zero deformation by all linear coordinate
   functionals reduces equations over arbitrary rings to dual numbers. -/
def linchange (ℓ : R →ₗ[K] K) (a : K) (y : R) : Jet K 2 :=
  algebraMap K _ a + tau K 2 * algebraMap K _ (ℓ (y - algebraMap K R a))

theorem linchange_eval {ι : Type} (J : Ideal R) (hj : J^2 = ⊥)
    (ℓ : R →ₗ[K] K) (v : ι → K) (u : ι → R)
    (hd : ∀ i, u i - algebraMap K R (v i) ∈ J) (p : MvPolynomial ι K) :
    aeval (fun i => linchange ℓ (v i) (u i)) p =
        linchange ℓ (eval v p) (aeval u p) ∧
      aeval u p - algebraMap K R (eval v p) ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linchange]
  | add p q p₁ q₁ =>
    rw [map_add,map_add,map_add,p₁.1,q₁.1,map_add]
    have e : aeval u p + aeval u q - (algebraMap K R (eval v p) + algebraMap K R (eval v q)) =
        (aeval u p - algebraMap K R (eval v p)) + (aeval u q - algebraMap K R (eval v q)) := by abel
    refine ⟨?_,e.symm ▸ J.add_mem p₁.2 q₁.2⟩
    unfold linchange
    rw [map_add,map_add,e,map_add,map_add]
    ring
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,eval_X,ih.1]
    let a := eval v p
    let b := v i
    let x := aeval u p
    let y := u i
    have e : x*y - algebraMap K R (a*b) =
        a • (y - algebraMap K R b) + b • (x - algebraMap K R a) := by
      have h := ST.small_mul J hj ih.2 (hd i)
      rw [map_mul,Algebra.smul_def,Algebra.smul_def]
      change (x - algebraMap K R a) * (y - algebraMap K R b) = 0 at h
      linear_combination h
    change linchange ℓ a x * linchange ℓ b y = linchange ℓ (a*b) (x*y) ∧ _
    refine ⟨?_,?_⟩
    · unfold linchange
      rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul]
      have hz := tau_pow K 2
      linear_combination
        (algebraMap K (Jet K 2) (ℓ (x-algebraMap K R a)) *
          algebraMap K (Jet K 2) (ℓ (y-algebraMap K R b))) * hz
    · change x*y - algebraMap K R (a*b) ∈ J
      rw [e]
      exact J.add_mem (J.smul_of_tower_mem _ (hd i)) (J.smul_of_tower_mem _ ih.2)

theorem unitLin {g : GroupMatrices n R} (J : Ideal R) (hJ : J^2 = ⊥)
    (hd : ∀ i j, (g.val - 1) i j ∈ J) :
    (g⁻¹).val = 1 - (g.val - 1) := by
  apply Units.inv_eq_of_mul_eq_one_right
  have e := jmul_zero J hJ hd hd
  have ha : g.val = 1 + (g.val - 1) := by abel
  generalize g.val - 1 = v at e ha ⊢
  rw [ha,add_mul,one_mul,mul_sub,mul_one,e]
  abel

theorem deformed (X : Mat n K) :
    ∃ g : GroupMatrices n (Jet K 2), g.val = 1 + dilation (tau K 2) X ∧
      (g⁻¹).val = 1 - dilation (tau K 2) X := by
  let M := dilation (tau K 2) X
  have he : M*M = 0 := by
    have hx : ∀ i j, M i j ∈ layer (jetI K) 0 := by
      intro i j
      have h : tau K 2 ∈ layer (jetI K) 0 := by simpa using tau_mem K 0
      exact (layer (jetI K) 0).mul_mem_right _ h
    exact jmul_zero _ (layer_sq _ _) hx hx
  refine ⟨⟨1+M,1-M,?_,?_⟩,rfl,rfl⟩
  · rw [add_mul,one_mul,mul_sub,mul_one,he];abel
  · rw [sub_mul,one_mul,mul_add,mul_one,he];abel

theorem point_tangent_iff (J : Ideal R) (hJ : J^2 = ⊥)
    (g : GroupMatrices n R) (hd : ∀ i j, (g.val - 1) i j ∈ J) :
    Point H g ↔ ∀ ℓ : R →ₗ[K] K, (g.val - 1).map ℓ ∈ tangent H := by
  let base := coord (1 : MatGroup n K)
  let u := vec g
  have hi := unitLin J hJ hd
  have e (i : Slot n) : algebraMap K R (base i) = vec (1 : GroupMatrices n R) i := by
    have h := vec_map (algebraMap K R) (1 : MatGroup n K) i
    rw [map_one] at h
    exact h.symm
  have he (i : Slot n) : u i - algebraMap K R (base i) ∈ J := by
    rw [e]
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g⁻¹).val i j - (1 : Mat n R) i j ∈ J
      rw [hi,Matrix.sub_apply,sub_right_comm,sub_self,zero_sub]
      exact J.neg_mem (hd i j)
    · exact hd i j
  have evs (ℓ : R →ₗ[K] K) (w : GroupMatrices n (Jet K 2))
      (hw : w.val = 1 + dilation (tau K 2) ((g.val-1).map ℓ))
      (hw' : (w⁻¹).val = 1 - dilation (tau K 2) ((g.val-1).map ℓ)) :
      vec w = fun i => linchange ℓ (base i) (u i) := by
    have e' (i : Slot n) : algebraMap K (Jet K 2) (base i) = vec (1 : GroupMatrices n (Jet K 2)) i := by
      have h := vec_map (algebraMap K (Jet K 2)) (1 : MatGroup n K) i
      rw [map_one] at h
      exact h.symm
    funext i
    dsimp only [linchange]
    rw [e,e']
    rcases i with ⟨b,i,j⟩
    cases b <;> simp only [u,vec, Bool.false_eq_true,↓reduceIte,hw,hw',hi,
      Units.val_one,inv_one,dilation,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    rw [sub_right_comm,sub_self,zero_sub,map_neg,map_neg]
    ring
  constructor
  · intro hg ℓ
    obtain ⟨w,hw,hw'⟩ := deformed ((g.val-1).map ℓ)
    refine (mem_tangent_iff _ _).mpr ⟨w,?_,hw⟩
    intro p hp
    rw [evs ℓ w hw hw',(linchange_eval J hJ ℓ base u he p).1]
    have h0 : eval base p = 0 := hp 1
    have hz : aeval u p = 0 := hg p hp
    simp [h0,hz,linchange]
  · intro h p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro ℓ
    obtain ⟨w,hw,hw'⟩ := deformed ((g.val-1).map ℓ)
    obtain ⟨z,hz,heq⟩ := (mem_tangent_iff _ _).mp (h ℓ)
    have eq : z = w := Units.ext (heq.trans hw.symm)
    subst z
    have h0 : eval base p = 0 := hp 1
    have h1 := hz p hp
    rw [evs ℓ w hw hw',(linchange_eval J hJ ℓ base u he p).1,h0] at h1
    simp only [linchange,map_zero,sub_zero,zero_add] at h1
    by_contra hn
    have ht : tau K 2 = 0 := by
      have uni : IsUnit (algebraMap K (Jet K 2) (ℓ (aeval u p))) :=
        (isUnit_iff_ne_zero.mpr hn).map _
      exact uni.mul_left_inj.mp (by simpa using h1)
    have hh : (Polynomial.X : Polynomial K)^2 ∣ Polynomial.X := cut_zero.mp ht
    have := Polynomial.X_pow_dvd_iff.mp hh 1 (by decide)
    simp at this

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {R : Type} [CommRing R] [Algebra K R]

theorem point_mono {g : GroupMatrices n R} (h : H ≤ G) (hg : Point H g) : Point G g := by
  intro p hp
  exact hg p fun x => hp ⟨_,h x.property⟩

theorem tangent_mono (h : H ≤ G) : tangent H ≤ tangent G := by
  intro X hX
  obtain ⟨g,hg,hx⟩ := (mem_tangent_iff H X).mp hX
  exact (mem_tangent_iff _ _).mpr ⟨g,point_mono h hg,hx⟩

theorem jet_mem [IsAlgClosed K] (h : H ≤ G) (hc : ZClosed H) (hi : ZIrreducible H)
    (ht : tangent G ≤ tangent H) (m : Ideal R) (y : GroupMatrices n R)
    (hG : Point G y) (h0 : Point H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) y))
    (i : ℕ) : Point H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+1))) y) := by
  induction i with
  | zero =>
    have hh (M : Ideal R) (he : M = m) :
        Point H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk M) y) := by
      subst M
      exact h0
    exact hh _ (pow_one m)
  | succ i ih =>
    let f := down K m i
    let g := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m^(i+2))) y
    have hp : Point G g := hG.map (Ideal.Quotient.mkₐ K _)
    have hf : Function.Surjective f :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I:=m) (show i+1 ≤ i+2 by omega))
    obtain ⟨u,hu,he⟩ := ST.lift hi hc f hf ⟨2,layer_sq m i⟩ ih
    have hg : Matrix.GeneralLinearGroup.map f.toRingHom g =
        Matrix.GeneralLinearGroup.map f.toRingHom u := by
      rw [he]
      apply Units.ext
      apply Matrix.ext
      intro a b
      rfl
    have hd : ∀ a b, ((u⁻¹*g).val-1) a b ∈ layer m i := by
      apply (diff_ker_iff f.toRingHom _ 1).mpr
      rw [map_mul,map_inv,hg,inv_mul_cancel,map_one]
    have ht' := (point_tangent_iff _ (layer_sq m i) _ hd).mp ((point_mono h hu).inv.mul hp)
    have hd' : Point H (u⁻¹*g) := (point_tangent_iff _ (layer_sq m i) _ hd).mpr
      (fun ℓ => ht (ht' ℓ))
    have hfull := hu.mul hd'
    rwa [mul_inv_cancel_left] at hfull

/-- A closed connected subgroup with full tangent space equals its
    connected ambient matrix group. -/
theorem equal_of_tangent [IsAlgClosed K] (h : H ≤ G) (hc : ZClosed H) (hi : ZIrreducible H)
    (gi : ZIrreducible G) (ht : tangent G ≤ tangent H) :
    H = G := by
  let _ := ST.domain G gi
  let _ := ST.finiteCoord G
  let _ : IsNoetherianRing (PI.CQ.Tangent.OH G) :=
    Algebra.FiniteType.isNoetherianRing K (PI.CQ.Tangent.OH G)
  let m := mx (1 : G)
  have h1 : Point (R := (PI.CQ.Tangent.OH G) ⧸ m) H (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) (uni G)) := by
    rw [mx_eval]
    exact Point.const H.one_mem
  have all := jet_mem h hc hi ht m (uni G) (point_uni G) h1
  have hU : Point (R := PI.CQ.Tangent.OH G) H (uni G) := by
    intro p hp
    apply embedJets_injective K m (mx_proper (1 : G))
    funext i
    let f := Ideal.Quotient.mkₐ K (m^(i+1))
    change f (aeval (vec (uni G)) p) = f 0
    refine (MvPolynomial.comp_aeval_apply (vec (uni G)) f p).trans (Eq.trans ?_ (map_zero f).symm)
    have hv := all i p hp
    have e : vec (Matrix.GeneralLinearGroup.map f.toRingHom (uni G)) =
        fun j => f (vec (uni G) j) := funext (vec_map _ _)
    exact (congrArg (fun v => aeval v p) e.symm).trans hv
  apply le_antisymm h
  intro x hx
  have hy := hU.map (PI.CQ.Tangent.atPoint (PI.CQ.Tangent.OH G) ⟨x,hx⟩)
  have eq : Matrix.GeneralLinearGroup.map
      (PI.CQ.Tangent.atPoint (PI.CQ.Tangent.OH G) ⟨x,hx⟩).toRingHom (uni G) = x := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact gen_eval (true,a,b) ⟨x,hx⟩
  rw [eq] at hy
  exact hy.ofField hc


end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms PI.CQ.Tangent
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


def commIdeal (G : Subgroup (MatGroup n K)) (x : MatGroup n K) : Ideal (OH G) :=
  Ideal.span (Set.range (fun ij : Fin n × Fin n =>
    ((err x (uni G)).val - 1) ij.1 ij.2))

theorem kills_comm (x : MatGroup n K) {R : Type} [CommRing R] [Algebra K R]
    (f : OH G →ₐ[K] R) : commIdeal G x ≤ RingHom.ker f ↔
      Commute (Matrix.GeneralLinearGroup.map f.toRingHom (uni G)) (extGL R x) := by
  rw [commIdeal,Ideal.span_le]
  have hr : Set.range (fun ij : Fin n × Fin n => ((err x (uni G)).val-1) ij.1 ij.2) ⊆
      (RingHom.ker f : Set (OH G)) ↔
        ∀ i j, ((err x (uni G)).val - 1) i j ∈ RingHom.ker f := by
    rw [Set.range_subset_iff]
    exact ⟨fun h i j => h (i,j),fun h a => h a.1 a.2⟩
  rw [hr]
  refine (diff_ker_iff f.toRingHom (err x (uni G)) 1).trans ?_
  unfold err
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_extGL,map_one]
  constructor
  · intro h
    apply Commute.symm
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).trans rfl
  · intro h
    rw [← h.eq]
    group

theorem vanishes_on_comm [IsAlgClosed K] (hc : ZClosed G) (x : MatGroup n K)
    (p : Reg n K) (hp : ∀ y ∈ G, Commute y x → eval (coord y) p = 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ (R : Type) [CommRing R] [Algebra K R] (g : GroupMatrices n R),
      Point G g → Commute g (extGL R x) → (aeval (vec g) p)^k = 0 := by
  let _ := finiteCoord G
  let I := commIdeal G x
  let a := aeval (gen G) p
  let q := Ideal.Quotient.mkₐ K I
  have hn : IsNilpotent (q a) := by
    refine PI.SS.nilpotent_of_vanishes (K := K) (A := (OH G) ⧸ I) (q a) ?_
    intro f
    let φ := f.comp q
    have hz : commIdeal G x ≤ RingHom.ker φ := by
      intro b hb
      change f (Ideal.Quotient.mk I b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
    let u := Matrix.GeneralLinearGroup.map φ.toRingHom (uni G)
    have hG : u ∈ G := ((point_uni G).map φ).ofField hc
    have hco : Commute u x := by
      simpa only [extGL_self] using (kills_comm x φ).mp hz
    have hev := hp u hG hco
    change φ (aeval (gen G) p) = 0
    refine (MvPolynomial.comp_aeval_apply (gen G) φ p).trans ?_
    have eq : (fun i => φ (gen G i)) = vec u := by
      funext i
      rw [gen_uni]
      exact (vec_map _ _ _).symm
    rw [eq,aeval_eq_eval]
    exact hev
  obtain ⟨k,hk⟩ := hn
  have hmem : a^(k+1) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (a^(k+1)) = 0
    rw [map_pow,pow_succ,hk,zero_mul]
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro R _ _ g hg hcom
  obtain ⟨φ,rfl⟩ := realize hg
  have hz : φ (a^(k+1)) = 0 := ((kills_comm x φ).mpr hcom) hmem
  have e : vec (Matrix.GeneralLinearGroup.map φ.toRingHom (uni G)) =
      fun i => φ (gen G i) := by
    funext i
    rw [vec_map,gen_uni]
    rfl
  rw [map_pow] at hz
  rw [e,← comp_aeval_apply]
  exact hz

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms PI.CQ.Tangent
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {A : Type} [CommRing A] [Algebra K A]

set_option maxHeartbeats 1600000 in
theorem correct_strong (m : Ideal A) (i : ℕ) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (c : ST.GroupMatrices n (A ⧸ m^(i+2))) (hp : Point H c)
    (hb : Matrix.GeneralLinearGroup.map (residue K m i).toRingHom
      (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) = extGL _ x)
    (hd : Commute (Matrix.GeneralLinearGroup.map (down K m i).toRingHom c) (extGL _ x)) :
    ∃ u : ST.GroupMatrices n (A ⧸ m^(i+2)), Point H u ∧ Matrix.GeneralLinearGroup.map (down K m i).toRingHom u = 1 ∧ Commute (u*c*u⁻¹) (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom (u*c*u⁻¹) = extGL _ x := by
  let I := baseIdeal m i
  let J := layer m i
  have hc : ∀ a b, (c.val - (extGL (A ⧸ m^(i+2)) x).val) a b ∈ I := by
    apply (diff_ker_iff (residue K m (i+1)).toRingHom c _).mpr
    rw [map_extGL,project_comp,hb]
  have he : ∀ a b, ((err x c).val - 1) a b ∈ J := by
    apply (diff_ker_iff (down K m i).toRingHom (err x c) 1).mpr
    unfold err
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_extGL,map_one,← hd.eq]
    group
  have hX : Point H (extGL (A ⧸ m^(i+2)) x) := Point.const hx
  have hh : Point H (err x c) := ((hX.mul hp).mul hX.inv).mul hp.inv
  have im := err_image x I J (layer_le m i) (layer_mul m i) c hc he
  obtain ⟨u,hu,huJ,heq⟩ := correction x hx hs J (layer_sq m i) _ hh he im
  have hu0 : Matrix.GeneralLinearGroup.map (down K m i).toRingHom u = 1 := by
    rw [← map_one (Matrix.GeneralLinearGroup.map (down K m i).toRingHom)]
    exact (diff_ker_iff _ _ _).mp huJ
  refine ⟨u,hu,hu0,adjust x I J (layer_le m i) (layer_mul m i) c hc he u huJ heq,?_⟩
  rw [project_comp]
  simp only [map_mul,map_inv,hu0,one_mul,inv_one,mul_one,hb]


def toTwo (K : Type) [Field K] [Algebra K A] (m : Ideal A) (i : ℕ) :
    A ⧸ m^(i+2) →ₐ[K] A ⧸ m^2 := Ideal.Quotient.factorₐ K
      (Ideal.pow_le_pow_right (I:=m) (show 2 ≤ i+2 by omega))

theorem two_comp (m : Ideal A) (i : ℕ) :
    (toTwo K m i).toRingHom.comp (down K m (i+1)).toRingHom =
      (toTwo K m (i+1)).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem lift_comm [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (m : Ideal A) (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (y : GroupMatrices n (A ⧸ m^2)) (hy : Point H y)
    (h0 : Matrix.GeneralLinearGroup.map (residue K m 1).toRingHom y = extGL _ x)
    (hxy : Commute y (extGL _ x)) (i : ℕ) :
    ∃ z : GroupMatrices n (A ⧸ m^(i+2)), Point H z ∧ Commute z (extGL _ x) ∧
      Matrix.GeneralLinearGroup.map (residue K m (i+1)).toRingHom z = extGL _ x ∧
      Matrix.GeneralLinearGroup.map (toTwo K m i).toRingHom z = y := by
  induction i with
  | zero =>
    refine ⟨y,hy,hxy,h0,Units.ext ?_⟩
    apply Matrix.ext
    intro a b
    change toTwo K m 0 (y.val a b) = y.val a b
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (y.val a b)
    rw [← hw]
    rfl
  | succ i ih =>
    obtain ⟨z,hz,hcom,hbase,htwo⟩ := ih
    let f := down K m (i+1)
    have hf : Function.Surjective f :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I:=m) (show i+1+1 ≤ i+1+2 by omega))
    obtain ⟨c,hc',he⟩ := ST.lift hi hc f hf ⟨2,layer_sq m (i+1)⟩ hz
    have he' : Matrix.GeneralLinearGroup.map (down K m (i+1)).toRingHom c = z := he
    obtain ⟨u,hu,hu0,hfix,hred⟩ := correct_strong m (i+1) x hx hs c hc'
      (by rw [he'];exact hbase) (by rw [he'];exact hcom)
    refine ⟨_,(hu.mul hc').mul hu.inv,hfix,hred,?_⟩
    rw [← two_comp,← map_twice]
    have eq : Matrix.GeneralLinearGroup.map (down K m (i+1)).toRingHom (u*c*u⁻¹) = z := by
      rw [map_mul,map_mul,map_inv,hu0,he',one_mul,inv_one,mul_one]
    rw [eq,htwo]

theorem nil_jet_two {k : ℕ} (hk : 0 < k)
    (a : Jet K (2*k+2)) (ha : a^k = 0) : toTwo K (jetI K) (2*k) a = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change (cut K (2*k+2) p)^k = 0 at ha
  rw [← map_pow] at ha
  have h := cut_zero.mp ha
  change cut K 2 p = 0
  apply cut_zero.mpr
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hk.ne').mp
  rw [← pow_mul]
  exact dvd_trans (pow_dvd_pow _ (show 2*k ≤ 2*k+2 by omega)) h

theorem dual_comm [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (x : MatGroup n K) (hx : x ∈ H)
    (hs : (⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val) z) = ⊤)
    (y : GroupMatrices n (Jet K 2)) (hy : Point H y)
    (h0 : Matrix.GeneralLinearGroup.map (residue K (jetI K) 1).toRingHom y = extGL _ x)
    (hxy : Commute y (extGL _ x))
    (hf : ∀ a ∈ H, Commute a x → a ∈ B) : Point B y := by
  intro p hp
  obtain ⟨k,hk,hv⟩ := vanishes_on_comm hc x p (fun a ha h => hp ⟨a,hf _ ha h⟩)
  obtain ⟨z,hz,hcom,_,he⟩ := lift_comm hi hc (jetI K) x hx hs y hy h0 hxy (2*k)
  rw [← he]
  let f := toTwo K (jetI K) (2*k)
  have e : vec (Matrix.GeneralLinearGroup.map f.toRingHom z) = fun i => f (vec z i) :=
    funext (vec_map _ _)
  refine (congrArg (fun t => aeval t p) e).trans ?_
  refine (comp_aeval_apply (vec z) f p).symm.trans ?_
  exact nil_jet_two hk _ (hv _ z hz hcom)

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


theorem infinitesimal_comm (x : MatGroup n K) (X : Mat n K)
    (he : x.val * X * (x⁻¹).val = X) (g : GroupMatrices n (Jet K 2))
    (hg : g.val = 1 + tau K 2 • X.map (algebraMap K (Jet K 2))) :
    Commute g (extGL (Jet K 2) x) := by
  let u := extGL (Jet K 2) x
  have h : u*g*u⁻¹ = g := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,hg,mul_add,mul_one,add_mul,Units.mul_inv]
    exact congrArg (fun v => (1 : Mat n (Jet K 2)) + v)
      ((conj_lead (tau K 2) x X).trans (by rw [he]))
  exact Commute.symm (mul_inv_eq_iff_eq_mul.mp h)

theorem infinitesimal_base (X : Mat n K) (g : GroupMatrices n (Jet K 2))
    (hg : g.val = 1 + tau K 2 • X.map (algebraMap K (Jet K 2))) :
    Matrix.GeneralLinearGroup.map (residue K (jetI K) 1).toRingHom g = 1 := by
  let f := residue K (jetI K) 1
  have hz : f (tau K 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (show Polynomial.X ∈ jetI K from Ideal.subset_span (Set.mem_singleton _))
  apply Units.ext
  change f.toRingHom.mapMatrix g.val = 1
  rw [hg,map_add,map_one,add_eq_left]
  apply Matrix.ext
  intro i j
  change f (tau K 2 * algebraMap K _ (X i j)) = 0
  rw [map_mul,hz,zero_mul]

theorem zero_weight_le [IsAlgClosed K] (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (X : Mat n K) (hX : X ∈ tangent G) (hw : weight T 0 X) :
    X ∈ tangent T.t.range := by
  obtain ⟨t,ht⟩ := ST.reg_element T
  have hx := T.inside (show T.t t ∈ T.t.range from ⟨t,rfl⟩)
  have hs := ST.torus_semisimple T ⟨_,hx⟩ ⟨1,t,by simp⟩
  obtain ⟨g,hg,hval⟩ := (mem_tangent_iff G X).mp hX
  have he : (T.t t).val * X * ((T.t t)⁻¹).val = X := by
    simpa [ST.ev,wtEval] using hw t
  have hcom := infinitesimal_comm _ X he g hval
  let v := extGL (Jet K 2) (T.t t)
  have hy : Point G (g*v) := hg.mul (Point.const hx)
  have hb : Matrix.GeneralLinearGroup.map (residue K (jetI K) 1).toRingHom (g*v) =
      extGL _ (T.t t) := by
    dsimp only [v]
    rw [map_mul,infinitesimal_base X g hval,map_extGL,one_mul]
  have hc' : Commute (g*v) v := hcom.mul_left (Commute.refl _)
  have hmem : Point T.t.range (g*v) := dual_comm hi hc _ hx hs _ hy hb hc' (fun a ha h => ht a ha h.eq)
  have hvt : Point T.t.range v := Point.const (show T.t t ∈ T.t.range from ⟨t,rfl⟩)
  refine (mem_tangent_iff _ _).mpr ⟨g,?_,hval⟩
  simpa only [mul_inv_cancel_right] using hmem.mul hvt.inv

theorem group_of_weights [IsAlgClosed K] (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H)
    (ht : T.t.range ≤ H)
    (hroot : ∀ a : Weight r, a ≠ 0 → ∀ X : Mat n K, X ∈ tangent G → weight T a X →
      X ∈ tangent H) : G ≤ H := by
  apply le_of_eq
  symm
  apply equal_of_tangent hL hcL hiL hi
  have hs : stable T G := by
    intro t x hx
    have h := T.inside (show T.t t ∈ T.t.range from ⟨_,rfl⟩)
    exact G.mul_mem (G.mul_mem h hx) (G.inv_mem h)
  intro X hX
  obtain ⟨s,f,he,hf⟩ := decomp T G hs X hX
  rw [← he]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨hy,hw⟩ := hf a ha
  by_cases h : a = 0
  · subst a
    exact tangent_mono ht (zero_weight_le T hi hc _ hy hw)
  exact hroot a h _ hy hw

end
end FL
end


/- Matrix source: Unipotents.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
variable {T : TorusChart r G} {a : Weight r} {P Q : Mat n K[X]}
variable {Y : Mat n K} {g : GroupMatrices n K[X]}

theorem aeval_scalar (x : K) (p : K[X]) : aeval x p = p.eval x := by
  rw [aeval_def]
  exact eval₂_at_apply (RingHom.id K) (r := x) (p := p)

theorem polynomial_ext [Infinite K] {p q : K[X]}
    (h : ∀ x : K, aeval x p = aeval x q) : p = q := by
  apply Polynomial.funext
  intro x
  rw [← aeval_scalar,← aeval_scalar,h]

theorem mat_ext [Infinite K] (h : ∀ x : K, polyVal x P = polyVal x Q) : P = Q := by
  apply Matrix.ext
  intro i j
  exact polynomial_ext (fun x => congrArg (fun M : Mat n K => M i j) (h x))

theorem plug_ext [Infinite K] {g h : GroupMatrices n K[X]}
    (e : ∀ x : K, plug x g = plug x h) : g = h :=
  Units.ext (mat_ext (fun x => congrArg Units.val (e x)))

theorem poly_point [Infinite K] (e : ∀ x : K, plug x g ∈ H) : Point H g := by
  intro p hp
  apply polynomial_ext
  intro x
  rw [map_zero,MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  have he : (fun i => aeval x (vec g i)) = vec (plug x g) :=
    funext fun i => (vec_map (aeval x).toRingHom g i).symm
  rw [he]
  exact hp ⟨_,e x⟩

theorem map_plug {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (x : R) (g : GroupMatrices n K[X]) :
    Matrix.GeneralLinearGroup.map f.toRingHom (plug x g) = plug (f x) g :=
  Units.ext (map_polyVal f x g.val)

theorem plug_resize {R : Type} [CommRing R] [Algebra K R] (x : R)
    (g : GroupMatrices n K[X]) (u : K) :
    plug x (resize g u) = plug (algebraMap K R u * x) g :=
  Units.ext (eval_subVar g.val u x)

theorem eqv_of_action [Infinite K] (e : ∀ (t : SplitPoints r K) (x : K),
    T.t t * plug x g * (T.t t)⁻¹ = plug (ev a t * x) g) : equivariant T a g.val := by
  intro R _ _ u t
  have he : extGL K[X] (T.t t) * g * (extGL K[X] (T.t t))⁻¹ = resize g (ev a t) := by
    apply plug_ext
    intro x
    have hc : plug x (extGL K[X] (T.t t)) = T.t t :=
      (map_extGL (aeval x) (T.t t)).trans (extGL_self _)
    rw [map_mul,map_mul,map_inv,hc,plug_resize]
    exact e t x
  have h := congrArg (plug u) he
  rw [map_mul,map_mul,map_inv,plug_resize,show plug u (extGL K[X] (T.t t)) =
    extGL R (T.t t) from map_extGL (aeval u) (T.t t)] at h
  exact congrArg Units.val h

theorem first_coefficient {g : GroupMatrices n K[X]} (h : polyVal (0 : K) g.val = 1) :
    ∃ Y : Mat n K, polyVal (tau K 2) g.val = 1 + dilation (topCoeff K 0) Y := by
  have h1 : tau K 1 = 0 := by simpa using tau_pow K 1
  have hd : (down K (jetI K) 0).toRingHom.mapMatrix (polyVal (tau K 2) g.val) =
      polyVal (tau K 1) (1 : Mat n K[X]) := by
    rw [map_polyVal,down_tau,h1,polyVal_zero _ _ h,map_one]
  obtain ⟨Y,hy⟩ := layer_extract hd
  rw [map_one] at hy
  exact ⟨Y,hy⟩

theorem Curve.weight (h : Curve T H a Y g) : FL.weight T a Y := by
  have h1 : (plug (tau K 2) g).val =
      polyVal (tau K 2) (1 : Mat n K[X]) + dilation (topCoeff K 0) Y := by
    rw [plug_val,map_one,h.one,topCoeff,pow_one]
  intro t
  have e := leading_error (eqv_one T a) h1 t
  rw [plug_conj _ _ h.eqv,map_plug,stretch_tau,sub_self,show ((0+1 : ℕ) • a) = a from one_smul ℕ a] at e
  exact sub_eq_zero.mp (dilation_inj (i := 0) (e.symm.trans (dilation_eq_zero _).symm))

theorem Curve.tangent (h : Curve T H a Y g) : Y ∈ FL.tangent H :=
  (mem_tangent_iff _ _).mpr ⟨_,h.mem.map (aeval (tau K 2)),h.one⟩

theorem curve_ne [Infinite K] (h : Curve T H a Y g)
    (e : ∃ p : MvPolynomial (Fin n × Fin n) K,
      ∀ x : K, MvPolynomial.eval (fun b => (plug x g).val b.1 b.2) p = x) :
    Y ≠ 0 := by
  obtain ⟨p,hp⟩ := e
  let f := fun b : Fin n × Fin n => g.val b.1 b.2
  have he : MvPolynomial.aeval (R := K) f p = X := by
    apply polynomial_ext
    intro x
    rw [aeval_X,MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact hp x
  have loop (t : Jet K 2) : MvPolynomial.aeval (R := K)
      (fun b : Fin n × Fin n => polyVal t g.val b.1 b.2) p = t := by
    have h := congrArg (aeval t) he
    rw [MvPolynomial.comp_aeval_apply,aeval_X] at h
    exact h
  rintro rfl
  have h1 := h.one
  rw [dilation_eq_zero,add_zero] at h1
  have hz := polyVal_zero _ (Jet K 2) h.zero
  have heq : tau K 2 = 0 := by
    have h2 := loop (tau K 2)
    have h3 := loop 0
    rw [h1] at h2
    rw [hz] at h3
    exact h2.symm.trans h3
  exact top_ne K 0 (by rw [topCoeff,pow_one,heq])

theorem from_rootMap [IsAlgClosed K] {u : K → MatGroup n K} (hu : RootMap T H a u) :
    ∃ (Y : Mat n K) (g : GroupMatrices n K[X]),
      Y ∈ tangent H ∧ Y ≠ 0 ∧ weight T a Y ∧ Curve T H a Y g ∧ ∀ x : K, plug x g = u x := by
  obtain ⟨_,h0,ha,hm,hp,hr,hw⟩ := hu
  choose P he using hp
  let p : Mat n K[X] := Matrix.of P
  have hP (x : K) : polyVal x p = (u x).val := by
    apply Matrix.ext
    intro i j
    exact (aeval_scalar x (P i j)).trans (he _ _ x).symm
  let q := subVar p (-1)
  have hi : p*q = 1 := by
    apply mat_ext
    intro x
    have h : u x * u (-x) = 1 := by rw [←ha,add_neg_cancel,h0]
    rw [map_mul,show q = _ from rfl,eval_subVar,map_neg,map_one,neg_one_mul,hP,hP,map_one]
    exact congrArg Units.val h
  let g : GroupMatrices n K[X] := Units.mkOfMulEqOne p q hi
  have hg (x : K) : plug x g = u x := Units.ext (hP x)
  have hzero : polyVal (0 : K) g.val = 1 := by rw [← plug_val,hg,h0];rfl
  obtain ⟨Y,hY⟩ := first_coefficient (g := g) hzero
  rw [topCoeff,pow_one] at hY
  have hg' : Curve T H a Y g := by
    refine ⟨poly_point (fun x => by rw [hg];exact hm x),eqv_of_action ?_,
      eqv_of_action ?_,hzero,hY⟩
    · intro t x; rw [hg,hg]; exact hw t x
    · intro t x
      rw [map_inv,map_inv,hg,hg,show u (ev a t * x) =
        T.t t * u x * (T.t t)⁻¹ from (hw t x).symm,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  refine ⟨Y,g,hg'.tangent,curve_ne hg' ?_,hg'.weight,hg',hg⟩
  simpa only [hg] using hr

theorem positive_occurs [IsAlgClosed K] (h : Positive T H a) : occurs T H a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨Y,_,hy,hn,hw,_⟩ := from_rootMap hu
  exact ⟨Y,hy,hn,hw⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {U V : Mat n K}

def supported (T : TorusChart r G) (s : Set (Weight r)) : Submodule K (Mat n K) :=
  Submodule.span K {X | ∃ a ∈ s, weight T a X}

def additive (s : Set (Weight r)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a+b ∈ s

def ray (a : Weight r) : Set (Weight r) := {b | ∃ i : ℕ, 0 < i ∧ b = i • a}

theorem ray_add (a : Weight r) : additive (ray a) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact ⟨i+j,by omega,(add_smul _ _ _).symm⟩

theorem self_ray (a : Weight r) : a ∈ ray a := ⟨1,by omega,(one_smul ℕ a).symm⟩

theorem ray_zero (ha : a ≠ 0) : 0 ∉ ray a := by
  rintro ⟨i,hi,he⟩
  have q : (0:ℕ) • a = i • a := by rw [zero_smul,he.symm]
  exact hi.ne (IsAddTorsionFree.nsmul_left_injective ha q)

theorem additive.nsmul (hs : additive s) (ha : a ∈ s) (i : ℕ) (hi : 0 < i) : i • a ∈ s := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i; simpa using ha
    rw [succ_nsmul]
    exact hs _ (ih (by omega)) _ ha

theorem weight.supported (hw : weight T a U) (ha : a ∈ s) : U ∈ FL.supported T s :=
  Submodule.subset_span ⟨a,ha,hw⟩

theorem supported_mono (T : TorusChart r G) {s t : Set (Weight r)} (h : s ⊆ t) :
    supported T s ≤ supported T t := by
  apply Submodule.span_mono
  rintro X ⟨a,ha,hw⟩
  exact ⟨a,h ha,hw⟩

theorem support_product {p q : Set (Weight r)}
    (h : ∀ a ∈ s, ∀ b ∈ p, a+b ∈ q) (hu : U ∈ supported T s)
    (hv : V ∈ supported T p) : U*V ∈ supported T q := by
  induction hu using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hx⟩ := hx
    induction hv using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨b,hb,hy⟩ := hy
      exact (weight_mul hx hy).supported (h _ ha _ hb)
    | zero => simp
    | add Y Z _ _ hY hZ =>
      rw [mul_add]
      exact (supported T q).add_mem hY hZ
    | smul c Y _ hY =>
      rw [Matrix.mul_smul]
      exact (supported T q).smul_mem c hY
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [add_mul]
    exact (supported T q).add_mem hX hY
  | smul c X _ hX =>
    rw [Matrix.smul_mul]
    exact (supported T q).smul_mem c hX

theorem additive.mul_mem (hs : additive s) (hu : U ∈ supported T s)
    (hv : V ∈ supported T s) : U*V ∈ supported T s := support_product hs hu hv

theorem support_conj (hu : U ∈ supported T s) (t : SplitPoints r K) :
    (T.t t).val * U * ((T.t t)⁻¹).val ∈ supported T s := by
  induction hu using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    rw [hw t]
    exact (supported T s).smul_mem _ (hw.supported ha)
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [mul_add,add_mul]
    exact (supported T s).add_mem hX hY
  | smul c X _ hX =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact (supported T s).smul_mem c hX

theorem support_conj_sub {x : MatGroup n K} (h : x.val-1 ∈ supported T s)
    (t : SplitPoints r K) : (T.t t * x * (T.t t)⁻¹).val - 1 ∈ supported T s := by
  have he := support_conj h t
  rw [Units.val_mul,Units.val_mul]
  rwa [mul_sub,mul_one,sub_mul,show (T.t t).val * ((T.t t)⁻¹).val = 1 from
    (T.t t).val_inv] at he

theorem support_sub_mul (hs : additive s) (hu : U-1 ∈ supported T s)
    (hv : V-1 ∈ supported T s) : U*V-1 ∈ supported T s := by
  have h := (supported T s).add_mem (hs.mul_mem hu hv) ((supported T s).add_mem hu hv)
  rw [sub_mul,mul_sub,mul_one,one_mul] at h
  convert h using 1
  abel

def flow (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (s : Set (Weight r))
    (hs : additive s) : Subgroup (MatGroup n K) where
  carrier := {x | x ∈ H ∧ x.val - 1 ∈ supported T s ∧ (x⁻¹).val - 1 ∈ supported T s}
  one_mem' := by
    refine ⟨H.one_mem,?_,?_⟩ <;> simp
  inv_mem' := by
    rintro x ⟨hx,hx',hx''⟩
    exact ⟨H.inv_mem hx,hx'',by rwa [inv_inv]⟩
  mul_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨H.mul_mem hx hy,support_sub_mul hs hx' hy',
      by rw [mul_inv_rev];exact support_sub_mul hs hy'' hx''⟩

def stream (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    Subgroup (MatGroup n K) := flow T H (ray a) (ray_add a)

theorem flow_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (s : Set (Weight r))
    (hs : additive s) : flow T H s hs ≤ H := fun _ h => h.1

theorem stream_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    stream T H a ≤ H := flow_le _ _ _ _

theorem flow_stable (h : stable T H) (hs : additive s) : stable T (flow T H s hs) := by
  intro t x hx
  refine ⟨h t x hx.1,support_conj_sub hx.2.1 t,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact support_conj_sub hx.2.2 t

theorem stream_stable (h : stable T H) (a : Weight r) : stable T (stream T H a) :=
  flow_stable h _

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {U V : Mat n K}

theorem entry_support (h : U ∈ supported T s) (i j : Fin n) :
    (fun t => ((T.t t).val * U * ((T.t t)⁻¹).val) i j) ∈
      Submodule.span K ((fun (a : Weight r) (t : SplitPoints r K) => ev a t) '' s) := by
  let L := Submodule.span K ((fun (a : Weight r) (t : SplitPoints r K) => ev a t) '' s)
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    have he : (fun t => ((T.t t).val * X * ((T.t t)⁻¹).val) i j) =
        X i j • (fun t : SplitPoints r K => ev a t) := by
      funext t
      rw [hw t,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [he]
    exact L.smul_mem _ (Submodule.subset_span ⟨a,ha,rfl⟩)
  | zero =>
    simp only [mul_zero,zero_mul,Matrix.zero_apply]
    exact L.zero_mem
  | add X Y _ _ hX hY =>
    simp only [mul_add,add_mul,Matrix.add_apply]
    exact L.add_mem hX hY
  | smul c X _ hX =>
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]
    exact L.smul_mem c hX

theorem unit_weight (T : TorusChart r G) : weight T 0 1 := by
  intro t
  rw [mul_one,show (T.t t).val * ((T.t t)⁻¹).val = 1 from (T.t t).val_inv]
  simp [ev,wtEval]

theorem chain_step (h : U ∈ supported T s) (P Q : Mat n K) (hn : P * (U * Q) ≠ 0) :
    ∃ a ∈ s, ∃ Y : Mat n K, weight T a Y ∧ P * (Y * Q) ≠ 0 := by
  by_contra! hbad
  apply hn
  clear hn
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    exact hbad a ha X hw
  | zero => simp
  | add X Y _ _ hX hY => rw [add_mul,mul_add,hX,hY,add_zero]
  | smul c X _ hX => rw [Matrix.smul_mul,Matrix.mul_smul,hX,smul_zero]

variable [IsAlgClosed K]

theorem support_of_weight (h : U ∈ supported T s) (hw : weight T a U) (hu : U ≠ 0) :
    a ∈ s := by
  obtain ⟨i,j,hij⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! he
    exact hu (Matrix.ext he)
  by_contra hn
  have lin : LinearIndependent K (fun (b : Weight r) (t : SplitPoints r K) => ev b t) :=
    PI.CQ.char_independent
  apply lin.notMem_span_image hn
  let L := Submodule.span K ((fun (a : Weight r) (t : SplitPoints r K) => ev a t) '' s)
  have he := L.smul_mem (U i j)⁻¹ (entry_support h i j)
  convert he using 1
  funext t
  rw [Pi.smul_apply, hw t, Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm,inv_mul_cancel₀ hij,mul_one]

def spectrum (T : TorusChart r G) := {a : Weight r | ∃ X : Mat n K, X ≠ 0 ∧ weight T a X}

omit [IsAlgClosed K] in
theorem nonzero_chain (hs : additive s) (hz : 0 ∉ s) (hu : U ∈ supported T s)
    (m : ℕ) (hw : weight T a V) (hn : U^m * V ≠ 0) :
    ∃ d : Finset (Weight r), m ≤ d.card ∧
      (∀ b ∈ d, b ∈ spectrum T) ∧ (∀ b ∈ d, b-a ∈ s) := by
  classical
  induction m generalizing a V with
  | zero => exact ⟨∅,Nat.zero_le _,by simp,by simp⟩
  | succ m ih =>
    rw [pow_succ,mul_assoc] at hn
    obtain ⟨b,hb,X,hX,hne⟩ := chain_step hu _ _ hn
    have hY := weight_mul hX hw
    obtain ⟨d,hd,hf,hd'⟩ := ih hY hne
    have hn' : b+a ∉ d := by
      intro h
      apply hz
      simpa using hd' _ h
    refine ⟨insert (b+a) d,by rw [Finset.card_insert_of_notMem hn'];omega,?_,?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact ⟨X*V,fun he => hne (by rw [he,mul_zero]),hY⟩
      · exact hf c hc
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · simpa using hb
      · rw [show c-a = c-(b+a)+b by abel]
        exact hs _ (hd' _ hc) _ hb

theorem support_nil (hs : additive s) (hz : 0 ∉ s) (hu : U ∈ supported T s) :
    IsNilpotent U := by
  classical
  let d := (finite_weights T).toFinset
  refine ⟨d.card+1,?_⟩
  by_contra he
  obtain ⟨e,he',hsub,_⟩ := nonzero_chain hs hz hu _ (unit_weight T)
    (show U^(d.card+1) * 1 ≠ 0 by rwa [mul_one])
  have hh : e ⊆ d := fun b hb => (Set.Finite.mem_toFinset _).mpr (hsub b hb)
  exact (Nat.not_succ_le_self _ (he'.trans (Finset.card_le_card hh)))

theorem support_inverse (hs : additive s) (hz : 0 ∉ s) {x : MatGroup n K}
    (hx : x.val - 1 ∈ supported T s) : (x⁻¹).val-1 ∈ supported T s := by
  let D := x.val - 1
  have h0 : D * (x⁻¹).val = 1 - (x⁻¹).val := by
    rw [show D = _ from rfl,sub_mul,one_mul,show x.val*(x⁻¹).val = 1 from x.val_inv]
  obtain ⟨m,hm⟩ := support_nil hs hz hx
  have aux (m : ℕ) (hm : D^m = 0) : D * (x⁻¹).val ∈ supported T s := by
    suffices h : D^m * (D * (x⁻¹).val) ∈ supported T s → D * (x⁻¹).val ∈ supported T s by
      exact h (by rw [hm,zero_mul];exact (supported T s).zero_mem)
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      apply ih
      have hp : D^(m+1) ∈ supported T s := by
        clear ih h
        induction m with
        | zero => rw [pow_one]; exact hx
        | succ j ih => rw [pow_succ]; exact hs.mul_mem ih hx
      have he : D^m * (D * (x⁻¹).val) =
          D^(m+1) - D^(m+1) * (D * (x⁻¹).val) := by
        rw [← mul_assoc,← pow_succ,h0,mul_sub,mul_one,sub_sub_cancel]
      rw [he]
      exact (supported T s).sub_mem hp h
  have h := aux m hm
  rw [h0] at h
  simpa using (supported T s).neg_mem h

theorem mem_flow_iff (hs : additive s) (hz : 0 ∉ s) (x : MatGroup n K) :
    x ∈ flow T H s hs ↔ x ∈ H ∧ x.val - 1 ∈ supported T s :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,support_inverse hs hz h.2⟩⟩

theorem flow_unipotent (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (s : Set (Weight r))
    (hs : additive s) (hz : 0 ∉ s) : AllUnipotent (flow T H s hs) :=
  fun _ hx => support_nil hs hz hx.2.1

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {U : Mat n K}

def obs (b : Bool) (ℓ : Mat n K →ₗ[K] K) : Reg n K :=
  ∑ i, ∑ j, (MvPolynomial.X (b,i,j) - MvPolynomial.C ((1 : Mat n K) i j)) *
    MvPolynomial.C (ℓ (Matrix.single i j 1))

theorem lin_formula (ℓ : Mat n K →ₗ[K] K) (Y : Mat n K) :
    (∑ i, ∑ j, Y i j * ℓ (Matrix.single i j 1)) = ℓ Y := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := ℓ.map_smul (Y i j) (Matrix.single i j 1)
  rw [Matrix.smul_single,smul_eq_mul,mul_one,smul_eq_mul] at h
  exact h.symm

theorem eval_obs (b : Bool) (ℓ : Mat n K →ₗ[K] K) (x : MatGroup n K) :
    MvPolynomial.eval (entriesInv x) (obs b ℓ) =
      ℓ ((if b then x.val else (x⁻¹).val) - 1) := by
  simp only [obs,map_sum,map_sub,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,entriesInv]
  cases b
  · exact (lin_formula ℓ ((x⁻¹).val-1)).trans (ℓ.map_sub _ _)
  · exact (lin_formula ℓ (x.val-1)).trans (ℓ.map_sub _ _)

theorem eval_tangent_obs (ℓ : Mat n K →ₗ[K] K) {g : GroupMatrices n (Jet K 2)}
    (h : g.val = 1 + dilation (tau K 2) U) :
    MvPolynomial.aeval (vec g) (obs true ℓ) =
      tau K 2 * algebraMap K (Jet K 2) (ℓ U) := by
  rw [← lin_formula ℓ U]
  simp only [obs,map_sum,map_sub,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : vec g (true,i,j) = algebraMap K (Jet K 2) ((1 : Mat n K) i j) +
      tau K 2 * algebraMap K (Jet K 2) (U i j) := by
    change g.val i j = _
    rw [h,Matrix.add_apply]
    have h1 := congrArg (fun M : Mat n (Jet K 2) => M i j)
      (map_one (algebraMap K (Jet K 2)).mapMatrix)
    change algebraMap K (Jet K 2) ((1 : Mat n K) i j) = _ at h1
    rw [h1]
    rfl
  rw [e,add_sub_cancel_left,mul_assoc]

theorem obs_closed (S : Submodule K (Mat n K)) (b : Bool)
    (h : ∀ x ∈ H, (if b then x.val else (x⁻¹).val) - 1 ∈ S)
    (x : MatGroup n K)
    (hx : ∀ p : Reg n K, (∀ y ∈ H, MvPolynomial.eval (entriesInv y) p = 0) →
      MvPolynomial.eval (entriesInv x) p = 0) :
    (if b then x.val else (x⁻¹).val) - 1 ∈ S := by
  by_contra he
  obtain ⟨ℓ,hℓ,hl⟩ := Submodule.exists_le_ker_of_notMem he
  apply hℓ
  rw [← eval_obs]
  exact hx _ fun y hy => (eval_obs b ℓ y).trans (LinearMap.mem_ker.mp (hl (h y hy)))

theorem tangent_supported (S : Submodule K (Mat n K)) (h : ∀ x ∈ H, x.val - 1 ∈ S) :
    tangent H ≤ S := by
  intro Y hY
  obtain ⟨g,hg,e⟩ := (mem_tangent_iff H Y).mp hY
  by_contra he
  obtain ⟨ℓ,hℓ,hl⟩ := Submodule.exists_le_ker_of_notMem he
  have hv (y : H) : MvPolynomial.eval (PI.coord y.val) (obs true ℓ) = 0 :=
    (eval_obs true ℓ _).trans (LinearMap.mem_ker.mp (hl (h _ y.property)))
  have eq := hg _ hv
  rw [eval_tangent_obs (U := Y) ℓ e] at eq
  apply hℓ
  apply top_cancel (i := 0)
  rw [topCoeff,pow_one,map_zero,mul_zero]
  exact eq

theorem flow_closed (T : TorusChart r G) (hc : ZClosed H) (hs : additive s) :
    ZClosed (flow T H s hs) := by
  intro x hx
  refine ⟨hc _ (fun p h => hx p fun g hg => h g hg.1),?_,?_⟩
  · exact obs_closed (H := flow T H s hs) _ true (fun _ hg => hg.2.1) x hx
  · exact obs_closed (H := flow T H s hs) _ false (fun _ hg => hg.2.2) x hx

theorem stream_closed (T : TorusChart r G) (hc : ZClosed H) (a : Weight r) :
    ZClosed (stream T H a) := flow_closed T hc _

theorem tangent_flow_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (hs : additive s) :
    tangent (flow T H s hs) ≤ supported T s :=
  tangent_supported _ fun _ hg => hg.2.1

theorem occurs_flow_mem [IsAlgClosed K] {hs : additive s} (h : occurs T (flow T H s hs) a) :
    a ∈ s := by
  obtain ⟨X,hx,hn,hw⟩ := h
  exact support_of_weight (tangent_flow_le T H hs hx) hw hn

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}
    {P : Mat n K[X]} {g : GroupMatrices n K[X]}

theorem coeff_resize (z : K) (p : K[X]) (i : ℕ) :
    (aeval (C z * X) p).coeff i = z^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial d c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow,mul_pow]
    change (C c * (C z ^ d * X^d)).coeff i = _
    rw [← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i; exact mul_comm _ _
    · rw [mul_zero]

def cmat (P : Mat n K[X]) (k : ℕ) : Mat n K :=
  Matrix.of fun i j => (P i j).coeff k

theorem cmat_weight (hp : equivariant T a P) (d : ℕ) :
    weight T (d • a) (cmat P d) := by
  intro t
  have h := hp (X : K[X]) t
  have he : polyVal (X : K[X]) P = P := by
    ext i j
    rw [polyVal_apply,aeval_X_left]
    rfl
  rw [he] at h
  apply Matrix.ext
  intro i j
  have e := congrArg (fun M : Mat n K[X] => (M i j).coeff d) h
  change (((extGL K[X] (T.t t)).val * P * ((extGL K[X] (T.t t))⁻¹).val) i j).coeff d =
    (aeval (C (ev a t) * X) (P i j)).coeff d at e
  rw [show (extGL K[X] (T.t t))⁻¹ = extGL K[X] (T.t t)⁻¹ from (map_inv _ _).symm,
      extVal, extVal, coeff_resize] at e
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    ev_nsmul,cmat, Matrix.of_apply,finsetSum_coeff,algebraMap_eq,coeff_mul_C,coeff_C_mul] at e ⊢
  exact e

theorem cmat_sum (P : Mat n K[X]) :
    ∃ d : ℕ, ∀ z : K, polyVal z P = ∑ i ∈ Finset.range (d+1), z^i • cmat P i := by
  let d := Finset.univ.sup (fun b : Fin n × Fin n => (P b.1 b.2).natDegree)
  refine ⟨d,fun z => ?_⟩
  apply Matrix.ext
  intro i j
  have h : (P i j).natDegree ≤ d :=
    Finset.le_sup (f := fun b : Fin n × Fin n => (P b.1 b.2).natDegree) (Finset.mem_univ (i,j))
  rw [polyVal_apply, Matrix.sum_apply]
  calc
    _ = aeval z (∑ k ∈ Finset.range (d+1), C ((P i j).coeff k)*X^k) :=
      congrArg _ (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le h))
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul,aeval_C,aeval_X_pow,Matrix.smul_apply,smul_eq_mul,mul_comm]
      rfl

theorem cmat_zero (P : Mat n K[X]) : cmat P 0 = polyVal (0 : K) P := by
  apply Matrix.ext
  intro i j
  rw [polyVal_apply,aeval_scalar,← coeff_zero_eq_eval_zero]
  rfl

theorem poly_in_support (hs : additive s) (ha : a ∈ s)
    (h : equivariant T a P) (he : polyVal (0 : K) P = 1) (z : K) :
    polyVal z P - 1 ∈ supported T s := by
  obtain ⟨d,hd⟩ := cmat_sum P
  rw [hd,Finset.sum_range_succ',pow_zero,one_smul,cmat_zero,he,add_sub_cancel_right]
  apply (supported T s).sum_mem
  intro i _
  exact (supported T s).smul_mem _ ((cmat_weight h _).supported (hs.nsmul ha _ (Nat.succ_pos _)))

theorem Curve.plug_flow (h : Curve T H a Y g) (hc : ZClosed H)
    (hs : additive s) (ha : a ∈ s) (z : K) : plug z g ∈ flow T H s hs := by
  have hq : polyVal (0 : K) (g⁻¹).val = 1 := by rw [← plug_val,map_inv,h.actual_zero,inv_one];rfl
  exact ⟨h.point hc z,poly_in_support hs ha h.eqv h.zero z,
    by rw [← map_inv];exact poly_in_support hs ha h.eqvinv hq z⟩

theorem Curve.plug_stream (h : Curve T H a Y g) (hc : ZClosed H)
    (z : K) : plug z g ∈ stream T H a := h.plug_flow hc (ray_add _) (self_ray _) z

theorem Curve.in_flow [Infinite K] (h : Curve T H a Y g) (hc : ZClosed H)
    (hs : additive s) (ha : a ∈ s) : Curve T (flow T H s hs) a Y g :=
  ⟨poly_point (h.plug_flow hc hs ha),h.eqv,h.eqvinv,h.zero,h.one⟩

theorem Curve.in_stream [Infinite K] (h : Curve T H a Y g) (hc : ZClosed H) :
    Curve T (stream T H a) a Y g := h.in_flow hc _ (self_ray a)

theorem tangent_flow [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (hs : additive s) (ha : a ∈ s) (hne : a ≠ 0)
    (hY : Y ∈ tangent H) (hw : weight T a Y) : Y ∈ tangent (flow T H s hs) := by
  obtain ⟨g,hg⟩ := curve T H hi hc ht hne hY hw
  exact (hg.in_flow hc hs ha).tangent

theorem tangent_stream [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (ht : stable T H) (hne : a ≠ 0)
    (hY : Y ∈ tangent H) (hw : weight T a Y) : Y ∈ tangent (stream T H a) :=
  tangent_flow hi hc ht (ray_add a) (self_ray a) hne hY hw

theorem root_in_flow [IsAlgClosed K] (hc : ZClosed H)
    {u : K → MatGroup n K} (h : RootMap T H a u)
    (hs : additive s) (ha : a ∈ s) (z : K) : u z ∈ flow T H s hs := by
  obtain ⟨Y,g,_,_,_,hg,he⟩ := from_rootMap h
  rw [← he]
  exact hg.plug_flow hc hs ha z

theorem root_in_stream [IsAlgClosed K] (hc : ZClosed H)
    {u : K → MatGroup n K} (h : RootMap T H a u) (z : K) : u z ∈ stream T H a :=
  root_in_flow hc h (ray_add a) (self_ray a) z

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open scoped Classical
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}

def towards (T : TorusChart r G) (b : Weight r) (Y : Mat n K) (z : K) : Mat n K :=
  if h : z = 0 then 0 else
    let t := coEval b (Units.mk0 z h)
    (T.t t).val * Y * ((T.t t)⁻¹).val

theorem towards_zero (T : TorusChart r G) (b : Weight r) (Y : Mat n K) :
    towards T b Y 0 = 0 := by simp [towards]

theorem towards_one (T : TorusChart r G) (b : Weight r) (Y : Mat n K) :
    towards T b Y 1 = Y := by
  have h : coEval b (1 : Kˣ) = 1 := by funext i; simp [coEval]
  simp [towards,h]

theorem towards_weight (hw : weight T a Y) (h : 0 < pairing a b) (z : K) :
    towards T b Y z = z^(pairing a b).toNat • Y := by
  by_cases hz : z = 0
  · rw [hz,towards_zero,zero_pow (by omega),zero_smul]
  · rw [towards,dite_eq_right hz]
    dsimp only
    rw [hw _,ev,eval_pair,← Int.toNat_of_nonneg h.le,zpow_natCast,Units.val_pow_eq_pow_val]
    rfl

theorem towards_poly (hb : ∀ a ∈ s, 0 < pairing a b) (h : Y ∈ supported T s) :
    ∃ P : Mat n K[X], ∀ z : K, polyVal z P = towards T b Y z := by
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨a,ha,hw⟩ := hx
    refine ⟨dilation (Polynomial.X ^ (pairing a b).toNat : Polynomial K) X, fun z => ?_⟩
    rw [polyVal_top,towards_weight hw (hb _ ha)]
    ext i j
    rfl
  | zero => exact ⟨0,fun z => by simp [towards]⟩
  | add U V _ _ hu hv =>
    obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq⟩ := hv
    refine ⟨p+q,fun z => ?_⟩
    rw [map_add,hp,hq]
    by_cases hz : z = 0 <;> simp [towards,hz,mul_add,add_mul]
  | smul c U _ hu =>
    obtain ⟨p,hp⟩ := hu
    refine ⟨C c • p,fun z => ?_⟩
    have he : polyVal z (C c • p) = c • polyVal z p := by
      apply Matrix.ext
      intro i j
      rw [polyVal_apply,Matrix.smul_apply,smul_eq_mul,map_mul,aeval_C,Matrix.smul_apply,
        polyVal_apply]
      rfl
    rw [he,hp]
    by_cases hz : z = 0 <;> simp [towards,hz]

def path (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) (z : K) : MatGroup n K :=
  if h : z = 0 then 1 else
    let t := coEval b (Units.mk0 z h)
    T.t t * x * (T.t t)⁻¹

theorem path_val (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) (z : K) :
    (path T b x z).val = 1 + towards T b (x.val-1) z := by
  by_cases hz : z = 0
  · subst z;rw [towards_zero,add_zero];simp [path]
  rw [path,dite_eq_right hz,towards,dite_eq_right hz]
  dsimp only
  let u := T.t (coEval b (Units.mk0 z hz))
  rw [mul_sub,mul_one,sub_mul,show u.val*(u⁻¹).val = 1 from u.val_inv]
  rw [add_sub_cancel]
  rfl

theorem path_inv (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) (z : K) :
    (path T b x z)⁻¹ = path T b x⁻¹ z := by
  by_cases hz : z = 0
  · simp [path,hz]
  rw [path,dite_eq_right hz,path,dite_eq_right hz]
  dsimp only
  group

theorem path_zero (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) :
    path T b x 0 = 1 := by simp [path]

theorem path_one (T : TorusChart r G) (b : Weight r) (x : MatGroup n K) :
    path T b x 1 = x := by
  apply Units.ext
  rw [path_val,towards_one,add_sub_cancel]

theorem path_mem {hs : additive s} (ht : stable T H) (b : Weight r)
    {x : MatGroup n K} (hx : x ∈ flow T H s hs) (z : K) :
    path T b x z ∈ flow T H s hs := by
  rw [path]
  split
  · exact (flow T H s hs).one_mem
  exact flow_stable ht hs _ x hx

theorem path_poly [Infinite K] {hs : additive s}
    (hb : ∀ a ∈ s, 0 < pairing a b)
    {x : MatGroup n K} (hx : x ∈ flow T H s hs) :
    ∃ g : GroupMatrices n K[X], ∀ z : K, plug z g = path T b x z := by
  obtain ⟨P,hP⟩ := towards_poly hb hx.2.1
  obtain ⟨Q,hQ⟩ := towards_poly hb hx.2.2
  have h1 (z : K) : polyVal z (1+P) = (path T b x z).val := by
    rw [map_add,map_one,hP,path_val]
  have h2 (z : K) : polyVal z (1+Q) = ((path T b x z)⁻¹).val := by
    rw [map_add,map_one,hQ,path_inv,path_val]
  have einv : (1+P)*(1+Q) = 1 := by
    apply mat_ext
    intro z
    rw [map_mul,h1,h2,map_one]
    exact (path T b x z).val_inv
  exact ⟨Units.mkOfMulEqOne _ _ einv,fun z => Units.ext (h1 z)⟩

theorem irr_paths [Infinite K]
    (hall : ∀ x ∈ H, ∃ g : GroupMatrices n K[X],
      plug (0 : K) g = 1 ∧ plug (1 : K) g = x ∧ ∀ z : K, plug z g ∈ H) : ZIrreducible H := by
  rintro p q ⟨x,hx,px⟩ ⟨y,hy,qy⟩
  obtain ⟨g,h0,h1,he⟩ := hall _ (H.mul_mem (H.inv_mem hx) hy)
  let v := extGL K[X] x * g
  have h (z : K) : plug z v = x * plug z g := by
    rw [show v = _ from rfl,map_mul,show plug z (extGL K[X] x) = x from
      (map_extGL (aeval z) x).trans (extGL_self _)]
  let L : Reg n K →ₐ[K] K[X] := MvPolynomial.aeval (vec v)
  have ev (z : K) (m : Reg n K) :
      aeval z (L m) = MvPolynomial.eval (entriesInv (plug z v)) m := by
    unfold L
    rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    have e : (fun i => aeval z (vec v i)) = vec (plug z v) :=
      funext fun i => (vec_map (aeval z).toRingHom v i).symm
    rw [e]
    rfl
  have hp : L p ≠ 0 := by
    intro hz
    apply px
    simpa only [hz,map_zero,h,h0,mul_one] using (ev 0 p).symm
  have hq : L q ≠ 0 := by
    intro hz
    apply qy
    simpa only [hz,map_zero,h,h1,mul_inv_cancel_left] using (ev 1 q).symm
  obtain ⟨z,hz⟩ : ∃ z : K, aeval z (L p * L q) ≠ 0 := by
    by_contra! h'
    exact mul_ne_zero hp hq (polynomial_ext fun z => by rw [h',map_zero])
  rw [map_mul,ev,ev] at hz
  exact ⟨_,by rw [h];exact H.mul_mem hx (he z),(mul_ne_zero_iff.mp hz).1,
    (mul_ne_zero_iff.mp hz).2⟩

theorem flow_irred [Infinite K] (ht : stable T H) (hs : additive s) (b : Weight r)
    (hb : ∀ a ∈ s, 0 < pairing a b) : ZIrreducible (flow T H s hs) := by
  apply irr_paths
  intro x hx
  obtain ⟨g,hg⟩ := path_poly hb hx
  exact ⟨g,(hg _).trans (path_zero _ _ _),(hg _).trans (path_one _ _ _),
    fun z => (hg z).symm ▸ path_mem ht b hx z⟩

theorem ray_direction (ha : a ≠ 0) : ∀ w ∈ ray a, 0 < pairing w a := by
  have pos : 0 < pairing a a := by
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,
      mul_self_pos.mpr hi⟩
  rintro _ ⟨i,hi,rfl⟩
  have he : pairing (i • a) a = (i:ℤ) * pairing a a := by
    simp only [pairing,Pi.smul_apply,nsmul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [he]
  exact mul_pos (by exact_mod_cast hi) pos

theorem stream_irred [Infinite K] (ht : stable T H) (ha : a ≠ 0) :
    ZIrreducible (stream T H a) := flow_irred ht _ a (ray_direction ha)

end
end FL
end


/- Matrix source: Streams.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}

theorem stable_of_le (ht : T.t.range ≤ H) : stable T H := by
  intro t x hx
  have h := ht (show T.t t ∈ T.t.range from ⟨_,rfl⟩)
  exact H.mul_mem (H.mul_mem h hx) (H.inv_mem h)

theorem occurs_mono (h : H ≤ D) (ho : occurs T H a) : occurs T D a := by
  obtain ⟨Z,hZ,hne,hw⟩ := ho
  exact ⟨Z,tangent_mono h hZ,hne,hw⟩

theorem flow_mono {t : Set (Weight r)} {hs : additive s} {ht : additive t}
    (hl : H ≤ D) (h : s ⊆ t) : flow T H s hs ≤ flow T D t ht := by
  intro x hx
  exact ⟨hl hx.1,supported_mono T h hx.2.1,supported_mono T h hx.2.2⟩

theorem stream_mono {s : Set (Weight r)} {hs : additive s}
    (hl : H ≤ D) (h : a ∈ s) : stream T H a ≤ flow T D s hs := by
  apply flow_mono hl
  rintro _ ⟨j,hj,rfl⟩
  exact hs.nsmul h j hj

theorem stream_sub (h : H ≤ D) (T : TorusChart r G) (a : Weight r) :
    stream T H a ≤ stream T D a := flow_mono h (fun _ hx => hx)

variable [IsAlgClosed K]

theorem tangent_flow_eq (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (hs : additive s) (hz : 0 ∉ s) :
    tangent (flow T H s hs) = tangent H ⊓ supported T s := by
  refine le_antisymm (le_inf (tangent_mono (flow_le _ _ _ _)) (tangent_flow_le _ _ _)) ?_
  intro X h
  obtain ⟨hx,hsx⟩ := (show X ∈ tangent H ∧ X ∈ supported T s from h)
  obtain ⟨d,f,he,hf⟩ := decomp T H ht X hx
  have hh : ∀ a ∈ d, f a ∈ supported T s := by
    apply extract
    intro t
    have h := support_conj hsx t
    rw [← he,Matrix.mul_sum,Matrix.sum_mul] at h
    exact (Finset.sum_congr rfl fun a ha => (hf a ha).2 t) ▸ h
  rw [← he]
  apply Submodule.sum_mem
  intro a ha
  by_cases h0 : f a = 0
  · rw [h0];exact Submodule.zero_mem _
  have hm := support_of_weight (hh a ha) (hf a ha).2 h0
  exact tangent_flow hi hc ht hs hm (by rintro rfl;exact hz hm) (hf a ha).1 (hf a ha).2

theorem tangent_stream_eq (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) :
    tangent (stream T H a) = tangent H ⊓ supported T (ray a) :=
  tangent_flow_eq hi hc ht _ (ray_zero ha)

theorem occurs_flow_iff (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (hs : additive s) (hz : 0 ∉ s) :
    occurs T (flow T H s hs) a ↔ occurs T H a ∧ a ∈ s := by
  refine ⟨fun h => ⟨occurs_mono (flow_le _ _ _ _) h,occurs_flow_mem h⟩,?_⟩
  rintro ⟨⟨X,hx,hn,hw⟩,ha⟩
  exact ⟨X,tangent_flow hi hc ht hs ha (by rintro rfl; exact hz ha) hx hw,hn,hw⟩

theorem occurs_stream_iff (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) : occurs T (stream T H a) b ↔ occurs T H b ∧ b ∈ ray a :=
  occurs_flow_iff hi hc ht _ (ray_zero ha)

theorem ray_root (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) (ho : occurs T H a) : ∃ i : ℕ, 0 < i ∧ Positive T H (i • a) := by
  let E := {i : ℕ | occurs T H (i • a)}
  have hf : E.Finite := (finite_occurs T H).preimage
    (IsAddTorsionFree.nsmul_left_injective ha).injOn
  have he : 1 ∈ E := by
    change occurs _ _ ((1:ℕ) • a)
    simpa using ho
  obtain ⟨i,hiE,hmax⟩ := hf.exists_maximalFor id E ⟨_,he⟩
  have hm {j : ℕ} (hj : j ∈ E) : j ≤ i := le_of_not_gt (fun he => he.not_ge (hmax hj he.le))
  have hpos : 0 < i := hm he
  have hn : i • a ≠ 0 := fun eq =>
    hpos.ne' (IsAddTorsionFree.nsmul_left_injective ha (eq.trans (zero_smul ℕ a).symm))
  refine ⟨i,hpos,root T H hi hc ht hn hiE ?_⟩
  intro j hj hji
  rw [← mul_smul] at hji
  have hh := hm (show j*i ∈ E from hji)
  nlinarith

theorem stream_eq_bot (ht : stable T H)
    (ha : a ≠ 0) (hn : ∀ b ∈ ray a, ¬ occurs T H b) :
    stream T H a = ⊥ := by
  have hbi : ZIrreducible (⊥ : Subgroup (MatGroup n K)) := by
    rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
    rw [Subgroup.mem_bot] at hx hy
    exact ⟨1,Subgroup.one_mem _,hx ▸ hp,hy ▸ hq⟩
  have hbc : ZClosed (⊥ : Subgroup (MatGroup n K)) := by
    intro g hg
    rw [Subgroup.mem_bot]
    apply Units.ext
    exact sub_eq_zero.mp (show g.val - 1 = 0 from
      (Submodule.mem_bot K).mp (obs_closed (H := ⊥) ⊥ true (by
        intro x hx
        rw [Subgroup.mem_bot] at hx
        subst x
        simp) _ hg))
  symm
  apply equal_of_tangent bot_le hbc hbi (stream_irred ht ha)
  intro X hx
  obtain ⟨d,f,he,hf⟩ := decomp T _ (stream_stable ht a) X hx
  rw [← he]
  apply Submodule.sum_mem
  intro b hb
  by_cases h0 : f b = 0
  · rw [h0];exact Submodule.zero_mem _
  have h : occurs T (stream T H a) b := ⟨_,(hf b hb).1,h0,(hf b hb).2⟩
  exact False.elim (hn b (occurs_flow_mem h) (occurs_mono (stream_le _ _ _) h))

theorem group_of_streams (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H)
    (ht : T.t.range ≤ H)
    (hr : ∀ a : Weight r, a ≠ 0 → occurs T G a → stream T G a ≤ H) :
    G ≤ H := by
  apply group_of_weights T hi hc hL hiL hcL ht
  intro a ha X hx hw
  by_cases h0 : X = 0
  · rw [h0];exact Submodule.zero_mem _
  exact tangent_mono (hr a ha ⟨X,hx,h0,hw⟩)
    (tangent_stream hi hc (stable_of_le T.inside) ha hx hw)

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c : Weight r} {s : Set (Weight r)} {Y : Mat n K}

def posRay (a : Weight r) : Set (Weight r) :=
  {b | ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i • a = j • b}

theorem self_posRay (a : Weight r) : a ∈ posRay a := ⟨1,1,by decide,by decide,rfl⟩

theorem posRay_add (a : Weight r) : additive (posRay a) := by
  rintro b ⟨i,j,hi,hj,hb⟩ c ⟨k,l,hk,hl,hc⟩
  refine ⟨l*i+j*k,l*j,by positivity,by positivity,?_⟩
  rw [add_smul,mul_smul,mul_smul,hb,hc,smul_add,mul_smul,smul_comm j l,mul_smul]

theorem posRay_symm (h : b ∈ posRay a) : a ∈ posRay b := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.symm⟩

theorem posRay_trans (h : b ∈ posRay a) (k : c ∈ posRay b) : c ∈ posRay a := by
  obtain ⟨i,j,hi,hj,hb⟩ := h
  obtain ⟨m,l,hm,hl,hc⟩ := k
  exact ⟨m*i,j*l,by positivity,by positivity,by rw [mul_smul,mul_smul,hb,smul_comm m j,hc]⟩

theorem posRay_eq (h : b ∈ posRay a) : posRay b = posRay a :=
  Set.Subset.antisymm (fun _ hx => posRay_trans h hx) (fun _ hx => posRay_trans (posRay_symm h) hx)

theorem ray_subset_posRay (a : Weight r) : ray a ⊆ posRay a := by
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,1,hi,by decide,(one_smul ℕ _).symm⟩

theorem posRay_zero (ha : a ≠ 0) : 0 ∉ posRay a := by
  rintro ⟨i,j,hi,_,he⟩
  rw [smul_zero] at he
  exact ray_zero ha ⟨_,hi,he.symm⟩

theorem pairing_natural (i : ℕ) (a b : Weight r) : pairing (i • a) b = (i:ℤ)*pairing a b := by
  simp only [pairing,Pi.smul_apply,nsmul_eq_mul,Finset.mul_sum,mul_assoc]

theorem posRay_direction (ha : a ≠ 0) : ∀ b ∈ posRay a, 0 < pairing b a := by
  rintro b ⟨i,j,hi,hj,he⟩
  have hp := ray_direction ha a (self_ray a)
  have h : 0 < pairing (i • a) a := by rw [pairing_natural]; positivity
  rw [he,pairing_natural] at h
  exact pos_of_mul_pos_right h (by positivity)

def posStream (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :=
  flow T H (posRay a) (posRay_add a)

theorem posStream_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    posStream T H a ≤ H := flow_le _ _ _ _

theorem posStream_sub (h : H ≤ D) (T : TorusChart r G) (a : Weight r) :
    posStream T H a ≤ posStream T D a := flow_mono h (fun _ hx => hx)

theorem posStream_eq (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (h : b ∈ posRay a) :
    posStream T H b = posStream T H a := by
  unfold posStream
  generalize_proofs hb ha
  congr 1
  exact posRay_eq h

theorem stream_le_posStream (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    stream T H a ≤ posStream T H a := flow_mono le_rfl (ray_subset_posRay a)

theorem posStream_stable (h : stable T H) (a : Weight r) : stable T (posStream T H a) :=
  flow_stable h _

theorem posStream_closed (T : TorusChart r G) (hc : ZClosed H) (a : Weight r) :
    ZClosed (posStream T H a) := flow_closed T hc _

theorem posStream_irred [Infinite K] (ht : stable T H) (ha : a ≠ 0) :
    ZIrreducible (posStream T H a) := flow_irred ht _ a (posRay_direction ha)

theorem root_in_posStream [IsAlgClosed K] (hc : ZClosed H)
    {u : K → MatGroup n K} (h : RootMap T H a u) (z : K) : u z ∈ posStream T H a :=
  stream_le_posStream T H a (root_in_stream hc h z)

variable [IsAlgClosed K]

theorem posStream_unipotent (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (ha : a ≠ 0) :
    AllUnipotent (posStream T H a) := flow_unipotent T H _ _ (posRay_zero ha)

theorem tangent_posStream_eq (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) :
    tangent (posStream T H a) = tangent H ⊓ supported T (posRay a) :=
  tangent_flow_eq hi hc ht _ (posRay_zero ha)

theorem occurs_posStream_iff (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) : occurs T (posStream T H a) b ↔ occurs T H b ∧ b ∈ posRay a :=
  occurs_flow_iff hi hc ht _ (posRay_zero ha)

theorem tangent_posStream_of_mem (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) (hb : b ∈ posRay a) (hY : Y ∈ tangent H) (hw : weight T b Y) :
    Y ∈ tangent (posStream T H a) := by
  rw [tangent_posStream_eq hi hc ht ha]
  exact ⟨hY,hw.supported hb⟩

theorem tangent_posStream (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) (hY : Y ∈ tangent H) (hw : weight T a Y) :
    Y ∈ tangent (posStream T H a) :=
  tangent_posStream_of_mem hi hc ht ha (self_posRay _) hY hw

theorem group_of_posStreams (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H)
    (ht : T.t.range ≤ H)
    (hr : ∀ a : Weight r, a ≠ 0 → occurs T G a → posStream T G a ≤ H) :
    G ≤ H := group_of_streams T hi hc hL hiL hcL ht
      (fun a ha ho => (stream_le_posStream T G a).trans (hr a ha ho))

end
end FL
end


/- Matrix source: Reflections.lean -/

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

def extreme {r : ℕ} (P : Set (Weight r)) (a : Weight r) : Prop :=
  a ∈ P ∧ ∀ b c : Weight r, b ∈ P → c ∈ P → ∀ k : ℤ, 0 < k → b + c = k • a → b = a

variable {r : ℕ}

/-- Average the finitely many restrictions of integral height functions.
The maps need only permute a finite set, and we never need finiteness of
the group acting on the entire character lattice. -/
theorem finite_average (A M : Set (Weight r)) (h : Weight r →+ ℤ)
    (ha : A.Finite) (hm : M ⊆ A) (hp : ∀ a ∈ M, 0 < h a) :
    ∃ F : Weight r →+ ℤ, (∀ a ∈ M, 0 < F a) ∧
      ∀ e : Weight r ≃+ Weight r, Set.BijOn e M M → Set.BijOn e A A →
        ∀ a ∈ A, F (e a) = F a := by
  classical
  let J := h '' A
  let Ω := {f : A → J // (∀ x : A, x.val ∈ M → 0 < (f x).val) ∧
    ∃ L : Weight r →+ ℤ, ∀ x : A, (f x).val = L x.val}
  let _ : Fintype A := ha.fintype
  let _ : Fintype J := (ha.image h).fintype
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let base : Ω := ⟨fun x => ⟨h x.val, Set.mem_image_of_mem h x.property⟩,
    fun x hx => hp x.val hx, h, fun _ => rfl⟩
  let _ : Nonempty Ω := ⟨base⟩
  choose L hL using fun f : Ω => f.property.2
  let F : Weight r →+ ℤ :=
    { toFun := fun a => ∑ f : Ω, L f a
      map_zero' := by simp
      map_add' := by intros; simp [Finset.sum_add_distrib] }
  refine ⟨F, ?_, ?_⟩
  · intro a hma
    refine Finset.sum_pos (s:=Finset.univ) (f:=fun f : Ω => L f a) ?_ Finset.univ_nonempty
    intro f _
    exact (hL f ⟨a,hm hma⟩) ▸ f.property.1 ⟨a,hm hma⟩ hma
  intro e hem hea a hA
  let E : A ≃ A := hea.equiv
  let act : Ω → Ω := fun f =>
    ⟨f.val ∘ E,fun x hx => f.property.1 (E x) (hem.mapsTo hx),
      (L f).comp e.toAddMonoidHom, fun x => hL f (E x)⟩
  have hi : Function.Injective act := by
    intro f g hfg
    apply Subtype.ext
    funext x
    obtain ⟨y,rfl⟩ := E.surjective x
    exact congrArg (fun u : Ω => u.val y) hfg
  let σ : Equiv.Perm Ω := Equiv.ofBijective act (Finite.injective_iff_bijective.mp hi)
  have hσ (f : Ω) : L f (e a) = L (σ f) a :=
    (hL f (E ⟨a,hA⟩)).symm.trans (hL (σ f) ⟨a,hA⟩)
  change (∑ f : Ω, L f (e a)) = ∑ f : Ω, L f a
  simp_rw [hσ]
  exact Equiv.sum_comp σ (fun f => L f a)

def face (P Q : Set (Weight r)) : Prop :=
  ∀ a ∈ Q, ∀ b c : Weight r, b ∈ P → c ∈ P → ∀ k : ℤ, 0 < k →
    b + c = k • a → b ∈ Q ∧ c ∈ Q

def slope (h L : Weight r →+ ℤ) (a : Weight r) : ℚ := (L a : ℚ) / (h a : ℚ)

theorem split_slope (h L : Weight r →+ ℤ) {a b c : Weight r} {k : ℤ}
    (ha : 0 < h a) (hb : 0 < h b) (hc : 0 < h c) (he : b + c = k • a)
    (hba : slope h L b ≤ slope h L a) (hca : slope h L c ≤ slope h L a) :
    slope h L b = slope h L a ∧ slope h L c = slope h L a := by
  have h1 : (0:ℚ) < h a := by exact_mod_cast ha
  have h2 : (0:ℚ) < h b := by exact_mod_cast hb
  have h3 : (0:ℚ) < h c := by exact_mod_cast hc
  have eq (f : Weight r →+ ℤ) : (f b : ℚ) + f c = (k : ℚ)*f a := by
    have := congrArg f he
    rw [map_add,map_zsmul,zsmul_eq_mul] at this
    exact_mod_cast this
  unfold slope at *
  rw [div_le_div_iff₀ h2 h1] at hba
  rw [div_le_div_iff₀ h3 h1] at hca
  rw [div_eq_div_iff h2.ne' h1.ne',div_eq_div_iff h3.ne' h1.ne']
  have hs : (L b:ℚ)*h a + (L c:ℚ)*h a = (L a:ℚ)*h b + (L a:ℚ)*h c := by
    rw [←add_mul,←mul_add,eq,eq]
    ring
  constructor <;> linarith

theorem maximize (P Q : Set (Weight r)) (h L : Weight r →+ ℤ)
    (hf : P.Finite) (hp : ∀ a ∈ P, 0 < h a) (hn : Q.Nonempty) (hs : Q ⊆ P)
    (hQ : face P Q) :
    ∃ T : Set (Weight r), T.Nonempty ∧ T ⊆ Q ∧ face P T ∧
      ∀ x ∈ T, ∀ y ∈ Q, slope h L y ≤ slope h L x := by
  classical
  have f := hf.subset hs
  obtain ⟨a,ha,hm⟩ := f.toFinset.exists_max_image (slope h L)
    (by obtain ⟨b,hb⟩ := hn; exact ⟨b,(Set.Finite.mem_toFinset _).mpr hb⟩)
  simp only [Set.Finite.mem_toFinset] at ha hm
  let T := {x ∈ Q | slope h L x = slope h L a}
  refine ⟨T,⟨a,ha,rfl⟩,fun x hx => hx.1,?_,?_⟩
  · intro x hx b c hb hc k hk he
    obtain ⟨hbq,hcq⟩ := hQ x hx.1 b c hb hc k hk he
    obtain ⟨e₁,e₂⟩ := split_slope h L (hp x (hs hx.1)) (hp b hb) (hp c hc) he
      ((hm b hbq).trans_eq hx.2.symm) ((hm c hcq).trans_eq hx.2.symm)
    exact ⟨⟨hbq,e₁.trans hx.2⟩,⟨hcq,e₂.trans hx.2⟩⟩
  · exact fun x hx y hy => (hm y hy).trans_eq hx.2.symm

def coordForm (i : Fin r) : Weight r →+ ℤ :=
  { toFun := fun x => x i
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem face_has_extreme (P Q : Set (Weight r)) (h : Weight r →+ ℤ) (hf : P.Finite)
    (hp : ∀ a ∈ P, 0 < h a) (hn : Q.Nonempty) (hs : Q ⊆ P) (hQ : face P Q)
    (hred : ∀ a ∈ P, ∀ b ∈ P, ∀ i j : ℤ, 0 < i → 0 < j → i • a = j • b → a=b) :
    ∃ a ∈ Q, extreme P a := by
  classical
  have refine_all (D : Finset (Fin r)) :
      ∃ T : Set (Weight r), T.Nonempty ∧ T ⊆ Q ∧ face P T ∧
        ∀ x ∈ T, ∀ y ∈ T, ∀ i ∈ D, slope h (coordForm i) x = slope h (coordForm i) y := by
    induction D using Finset.induction_on with
    | empty => exact ⟨Q,hn,Set.Subset.rfl,hQ,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨T,hT,ht,htf,he⟩ := ih
      obtain ⟨U,hU,hu,huf,hm⟩ := maximize P T h (coordForm i) hf hp hT (ht.trans hs) htf
      refine ⟨U,hU,hu.trans ht,huf,?_⟩
      intro x hx y hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_antisymm (hm y hy x (hu hx)) (hm x hx y (hu hy))
      exact he x (hu hx) y (hu hy) j hj
  obtain ⟨T,⟨a,ha⟩,ht,htf,he⟩ := refine_all Finset.univ
  have hap := hs (ht ha)
  refine ⟨a,ht ha,hap,?_⟩
  intro b c hb hc k hk heq
  have ht' := (htf a ha b c hb hc k hk heq).1
  refine hred b hb a hap (h a) (h b) (hp _ hap) (hp _ hb) ?_
  funext i
  have hi := he b ht' a ha i (Finset.mem_univ i)
  change (b i:ℚ) / h b = (a i:ℚ) / h a at hi
  have hb' : (0:ℚ) < h b := by exact_mod_cast hp _ hb
  have ha' : (0:ℚ) < h a := by exact_mod_cast hp _ hap
  rw [div_eq_div_iff hb'.ne' ha'.ne',mul_comm,mul_comm (a i:ℚ)] at hi
  change h a * b i = h b * a i
  exact_mod_cast hi

theorem no_missing {r : ℕ} (P M : Set (Weight r)) (height : Weight r →+ ℤ)
    (hf : P.Finite) (hp : ∀ a ∈ P, 0 < height a) (hm : M ⊆ P)
    (hred : ∀ a ∈ P, ∀ b ∈ P, ∀ i j : ℤ, 0 < i → 0 < j → i • a = j • b → a=b)
    (he : ∀ a, extreme P a → ∃ e : Weight r ≃+ Weight r, e a = -a ∧ Set.BijOn e M M ∧
      Set.BijOn e (P ∪ (fun x => -x) '' P) (P ∪ (fun x => -x) '' P)) : M = ∅ := by
  classical
  by_contra hne
  obtain ⟨m,hmm⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let A := P ∪ (fun x => -x) '' P
  have hA : A.Finite := hf.union (hf.image _)
  have hPA : P ⊆ A := Set.subset_union_left
  obtain ⟨F,hF,hperm⟩ := finite_average A M height hA (hm.trans hPA) (fun x hx => hp x (hm hx))
  have hface : face P P := fun _ _ _ _ hb hc _ _ _ => ⟨hb,hc⟩
  obtain ⟨Q,hQ,hq,hQf,hmax⟩ :=
    maximize P P height F hf hp ⟨m,hm hmm⟩ Set.Subset.rfl hface
  obtain ⟨a,ha,hae⟩ := face_has_extreme P Q height hf hp hQ hq hQf hred
  obtain ⟨e,hea,hem,heA⟩ := he a hae
  have hz := hperm e hem heA a (hPA hae.1)
  rw [hea,map_neg] at hz
  have hz' : F a = 0 := by omega
  have hpos : 0 < slope height F m :=
    div_pos (by exact_mod_cast hF m hmm) (by exact_mod_cast hp m (hm hmm))
  have hgt := hpos.trans_le (hmax a ha m (hm hmm))
  simp [slope,hz'] at hgt

end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}

def CorootIn (T : TorusChart r G) (L : Subgroup (MatGroup n K))
    (a b : Weight r) : Prop :=
  pairing a b = 2 ∧ ∃ g ∈ L, ∀ t, g * T.t t * g⁻¹ =
    T.t (t * coEval b (wtEval a t)⁻¹)

theorem corootIn_group (T : TorusChart r G) (a b : Weight r) :
    CorootIn T G a b ↔ CorootOf T a b := Iff.rfl

theorem pair_add (v w b : Weight r) : pairing (v+w) b = pairing v b + pairing w b := by
  simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem pair_sub_mul (v a b : Weight r) (z : ℤ) :
    pairing (v - z • a) b = pairing v b - z * pairing a b := by
  have e : ∀ i, (z • a) i = z * a i := fun _ => rfl
  simp only [pairing,Pi.sub_apply,e,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,Finset.mul_sum]

def reflWeight (a b v : Weight r) : Weight r := v - pairing v b • a

theorem reflWeight_sq {a b : Weight r} (hab : pairing a b = 2) (v : Weight r) :
    reflWeight a b (reflWeight a b v) = v := by
  unfold reflWeight
  rw [pair_sub_mul,hab,show pairing v b - pairing v b * 2 = -pairing v b by omega,neg_smul]
  abel

def reflection (a b : Weight r) (hab : pairing a b = 2) : Weight r ≃+ Weight r where
  toFun := reflWeight a b
  invFun := reflWeight a b
  left_inv := reflWeight_sq hab
  right_inv := reflWeight_sq hab
  map_add' u v := by unfold reflWeight; rw [pair_add,add_smul]; abel

theorem reflection_self {a b : Weight r} (hab : pairing a b = 2) :
    reflection a b hab a = -a := by
  change a - pairing a b • a = -a
  rw [hab,show (2:ℤ) = 1+1 by norm_num,add_smul,one_smul]
  abel

theorem wt_reflect (a b v : Weight r) (t : SplitPoints r K) :
    wtEval (reflWeight a b v) t = wtEval v (t * coEval b (wtEval a t)⁻¹) := by
  let z := pairing v b
  have h₁ : wtEval (reflWeight a b v) t = wtEval v t * ((wtEval a t)⁻¹)^z := by
    rw [inv_zpow,←zpow_neg]
    unfold wtEval
    rw [← Finset.prod_zpow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [←zpow_mul,←zpow_add]
    change t i ^ (v i - z * a i) = t i ^ (v i + a i * -z)
    congr 1
    ring
  rw [h₁, show z = pairing v b from rfl,← eval_pair]
  simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

theorem reflect_positive (T : TorusChart r G) {L U : Subgroup (MatGroup n K)}
    (hLU : L ≤ U) {a b v : Weight r} (he : CorootIn T L a b)
    (hv : Positive T U v) : Positive T U (reflWeight a b v) := by
  classical
  obtain ⟨hab,g,hg,he⟩ := he
  obtain ⟨u,hv,h0,hm,hin,hr,⟨F,hF⟩,ht⟩ := hv
  let w := fun x => g⁻¹ * u x * g
  refine ⟨w,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (reflection a b hab).map_ne_zero_iff.mpr hv
  · simp [w,h0]
  · intro x y
    dsimp only [w]
    rw [hm]
    group
  · intro x
    exact U.mul_mem (U.mul_mem (U.inv_mem (hLU hg)) (hin _)) (hLU hg)
  · choose p hp using hr
    intro i j
    refine ⟨∑ k, (∑ l, Polynomial.C ((g⁻¹).val i l) * p l k) *
      Polynomial.C (g.val k j),fun x => ?_⟩
    simp only [w,Units.val_mul,Matrix.mul_apply,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,hp]
  · let f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun ij =>
      ∑ k, (∑ l, MvPolynomial.C (g.val ij.1 l) * MvPolynomial.X (l,k)) *
        MvPolynomial.C ((g⁻¹).val k ij.2)
    refine ⟨MvPolynomial.bind₁ f F, fun x => ?_⟩
    have e : (fun ij => MvPolynomial.eval (fun b : Fin n × Fin n => (w x).val b.1 b.2)
        (f ij)) = (fun b : Fin n × Fin n => (u x).val b.1 b.2) := by
      have eq : g * w x * g⁻¹ = u x := by dsimp only [w]; group
      funext ij
      have h := congrArg (fun z : MatGroup n K => z.val ij.1 ij.2) eq
      simp only [Units.val_mul,Matrix.mul_apply] at h
      simpa only [f,map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X] using h
    have heval : ∀ z : Fin n × Fin n → K,
        MvPolynomial.eval z (MvPolynomial.bind₁ f F) =
          MvPolynomial.eval (fun i => MvPolynomial.eval z (f i)) F :=
      fun z => MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) z f F
    rw [heval,e,hF]
  · intro t x
    dsimp only [w]
    rw [wt_reflect,← ht,← he]
    group

theorem pos_mono (T : TorusChart r G) {H H' : Subgroup (MatGroup n K)}
    (hs : H ≤ H') {a : Weight r} (ha : Positive T H a) : Positive T H' a := by
  obtain ⟨u,hn,h0,hadd,hmem,hm⟩ := ha
  exact ⟨u,hn,h0,hadd,fun x => hs (hmem x),hm⟩

theorem pos_neg (T : TorusChart r G) {L : Subgroup (MatGroup n K)}
    (h : ∀ a, Positive T L a → ∃ b, CorootIn T L a b) {a : Weight r}
    (ha : Positive T L a) : Positive T L (-a) := by
  obtain ⟨b,hb⟩ := h a ha
  rw [← reflection_self hb.1]
  exact reflect_positive T le_rfl hb ha

theorem extreme_simple (T : TorusChart r G) (B : Subgroup (MatGroup n K))
    (a : Weight r) (ha : extreme {v | Positive T B v} a) : SimpleWeight T B a := by
  refine ⟨ha.1,?_⟩
  rintro ⟨b,c,hb,hc,he⟩
  have e := ha.2 b c hb hc 1 (by decide) (by rw [one_smul,he])
  rw [e] at he
  exact hc.choose_spec.1 (add_left_cancel (he.trans (add_zero _).symm))

theorem onto_of_square {X : Type} [Add X] (e : X ≃+ X) (s : Set X)
    (he : ∀ x, e (e x) = x) (h : Set.MapsTo e s s) : Set.BijOn e s s :=
  ⟨h,e.injective.injOn,fun x hx => ⟨e x,h hx,he x⟩⟩

theorem roots_in_levi (T : TorusChart r G) (B L : Subgroup (MatGroup n K))
    (hLG : L ≤ G) (hBG : B ≤ G) (height : Weight r →+ ℤ)
    (hf : Set.Finite {a | Positive T B a})
    (hp : ∀ a, Positive T B a → 0 < height a)
    (hred : ∀ a, Positive T B a → ∀ b, Positive T B b → ∀ i j : ℤ,
      0 < i → 0 < j → i • a = j • b → a = b)
    (hcover : ∀ a, Positive T G a → Positive T B a ∨ Positive T B (-a))
    (hG : ∀ a, Positive T G a → ∃ b, CorootOf T a b)
    (hL : ∀ a, Positive T L a → ∃ b, CorootIn T L a b)
    (hsimple : ∀ a b, SimpleWeight T B a → CorootOf T a b → Positive T L a) :
    ∀ a, Positive T G a → Positive T L a := by
  classical
  let P := {a | Positive T B a}
  let M := {a ∈ P | ¬ Positive T L a}
  let S := P ∪ (fun x => -x) '' P
  have allRoots : ∀ x, x ∈ S ↔ Positive T G x := by
    intro x
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact pos_mono T hBG hx
      exact pos_neg T hG (pos_mono T hBG hy)
    · intro hx
      rcases hcover x hx with hb|hb
      · exact Or.inl hb
      exact Or.inr ⟨-x,hb,neg_neg x⟩
  have emp : M = ∅ := by
    refine no_missing P M height hf hp (fun x h => h.1) hred ?_
    intro a ha
    obtain ⟨b,hb⟩ := hG a (pos_mono T hBG ha.1)
    have hal := hsimple a b (extreme_simple T B a ha) hb
    obtain ⟨d,hd⟩ := hL a hal
    let e := reflection a d hd.1
    have sq : ∀ x, e (e x) = x := reflWeight_sq hd.1
    refine ⟨e,reflection_self hd.1,onto_of_square e M sq ?_,onto_of_square e S sq ?_⟩
    · intro x hx
      have hxg := reflect_positive T hLG hd (pos_mono T hBG hx.1)
      refine ⟨?_,?_⟩
      · rcases hcover (e x) hxg with h|h
        · exact h
        have he : x + -(e x) = pairing x d • a := by
          change x + -(x - pairing x d • a) = pairing x d • a
          abel
        have hsum := congrArg height he
        rw [map_add,map_zsmul,zsmul_eq_mul] at hsum
        have hpos : 0 < pairing x d := by
          have hgt := add_pos (hp x hx.1) (hp _ h)
          rw [hsum] at hgt
          exact pos_of_mul_pos_left hgt (hp a ha.1).le
        exact False.elim (hx.2 ((ha.2 x _ hx.1 h _ hpos he).symm ▸ hal))
      · intro hl
        have hz : Positive T L (e (e x)) := reflect_positive T le_rfl hd hl
        exact hx.2 (sq x ▸ hz)
    · intro x hx
      exact (allRoots _).mpr (reflect_positive T hLG hd ((allRoots _).mp hx))
  have pos (a : Weight r) (ha : Positive T B a) : Positive T L a := by
    by_contra h
    have hx : a ∈ M := ⟨ha,h⟩
    rw [emp] at hx
    exact hx
  intro a ha
  rcases hcover a ha with h|h
  · exact pos a h
  simpa only [neg_neg] using pos_neg T hL (pos _ h)

end
end FL
end

section
/-! Extracting integral coroots without assuming that a character has
a section. In positive characteristic a statement about the kernel on
field points alone need not recover integral exponents. We instead use
matrix coefficients in the subalgebra generated by all powers. -/
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {H : Subgroup (MatGroup n K)}

theorem wt_mul (a : Weight r) (s t : SplitPoints r K) :
    wtEval a (s*t) = wtEval a s * wtEval a t := by
  simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

theorem wt_smul (a : Weight r) (t : SplitPoints r K) (m : ℤ) :
    wtEval (m • a) t = wtEval a t ^ m := by
  unfold wtEval
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←zpow_mul,mul_comm]
  rfl

theorem wt_sub (a b : Weight r) (t : SplitPoints r K) :
    wtEval (a-b) t = wtEval a t / wtEval b t := by
  simp only [wtEval,Pi.sub_apply,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]

def rayChar (a : Weight r) (m : ℤ) : SplitPoints r K →* K where
  toFun t := ((wtEval a t)^m : Kˣ)
  map_one' := by simp [wtEval]
  map_mul' := by intros; rw [wt_mul,mul_zpow,Units.val_mul]

def rayMonoid (a : Weight r) : Submonoid (SplitPoints r K → K) where
  carrier := Set.range fun m : ℤ => ((rayChar a m : SplitPoints r K →* K) : _ → K)
  one_mem' := ⟨0,by funext t; simp [rayChar]⟩
  mul_mem' := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n,by funext t; simp [rayChar,zpow_add]⟩

def rayAlg (a : Weight r) : Subalgebra K (SplitPoints r K → K) :=
  Algebra.adjoin K ((rayMonoid (K:=K) a) : Set (SplitPoints r K → K))

theorem power_mem (a : Weight r) (m : ℤ) :
    (fun t : SplitPoints r K => ((wtEval a t)^m : Kˣ).val) ∈ rayAlg a :=
  Algebra.subset_adjoin (s:=((rayMonoid (K:=K) a) : Set (SplitPoints r K → K))) ⟨m,rfl⟩

theorem hom_in_ray (a : Weight r) (f : SplitPoints r K →* K)
    (hf : (f : SplitPoints r K → K) ∈ rayAlg a) : ∃ m : ℤ, f = rayChar a m := by
  by_contra! hn
  have hne : f ∉ Set.range (rayChar a : ℤ → SplitPoints r K →* K) := by
    rintro ⟨m,hm⟩
    exact hn m hm.symm
  apply (linearIndependent_monoidHom (SplitPoints r K) K).notMem_span_image hne
  change (f : SplitPoints r K → K) ∈ (rayAlg a).toSubmodule at hf
  rw [rayAlg,Algebra.adjoin_eq_span,Submonoid.closure_eq] at hf
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨m,rfl⟩
  exact ⟨rayChar a m,⟨m,rfl⟩,rfl⟩

theorem const_mem (a : Weight r) (c : K) :
    (fun _ : SplitPoints r K => c) ∈ rayAlg a :=
  (rayAlg a).algebraMap_mem c

def rayEntries (a : Weight r) (f : SplitPoints r K → MatGroup n K) : Prop :=
  ∀ i j, (fun t => (f t).val i j) ∈ rayAlg a

theorem entries_const (a : Weight r) (g : MatGroup n K) :
    rayEntries a (fun _ => g) := fun _ _ => const_mem a _

theorem entries_mul {a : Weight r} {f g : SplitPoints r K → MatGroup n K}
    (hf : rayEntries a f) (hg : rayEntries a g) : rayEntries a (fun t => f t * g t) := by
  intro i j
  have he : (fun t => (f t * g t).val i j) =
      ∑ k, (fun t => (f t).val i k) * (fun t => (g t).val k j) := by
    funext t
    simp only [Units.val_mul,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]
  rw [he]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hf _ _) (hg _ _)

def aligned (T : TorusChart r H) (a : Weight r) : Subgroup (MatGroup n K) where
  carrier := {g | rayEntries a (fun t => T.t t * g * (T.t t)⁻¹) ∧
    rayEntries a (fun t => T.t t * g⁻¹ * (T.t t)⁻¹)}
  one_mem' := by simpa using And.intro (entries_const a (1:MatGroup n K)) (entries_const a (1:MatGroup n K))
  mul_mem' := by
    intro g h hg hh
    refine ⟨?_,?_⟩
    · convert entries_mul hg.1 hh.1 using 1
      funext t
      group
    · convert entries_mul hh.2 hg.2 using 1
      funext t
      group
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

theorem poly_ray (a : Weight r) (w : SplitPoints r K → K) (hw : w ∈ rayAlg a)
    (p : Polynomial K) : (fun t => p.eval (w t)) ∈ rayAlg a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact (rayAlg a).add_mem hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact (rayAlg a).mul_mem (const_mem a c) ((rayAlg a).pow_mem hw n)

theorem root_aligned (T : TorusChart r H) (L : Subgroup (MatGroup n K))
    (a : Weight r) (m : ℤ) (u : K → MatGroup n K) (hu : RootMap T L (m • a) u) (x : K) :
    u x ∈ aligned T a := by
  obtain ⟨_,ho,hm,_,hp,_,he⟩ := hu
  have h (x : K) : rayEntries a (fun t => T.t t * u x * (T.t t)⁻¹) := by
    intro i j
    obtain ⟨p,hp⟩ := hp i j
    simp only [he,hp,wt_smul]
    exact poly_ray a _ ((rayAlg a).mul_mem (power_mem a m) (const_mem a x)) _
  have hi : (u x)⁻¹ = u (-x) := inv_eq_of_mul_eq_one_right (by rw [←hm,add_neg_cancel,ho])
  exact ⟨h x,by rw [hi]; exact h (-x)⟩

theorem torus_aligned (T : TorusChart r H) (a : Weight r) :
    T.t.range ≤ aligned T a := by
  rintro _ ⟨x,rfl⟩
  have h (x : SplitPoints r K) : rayEntries a (fun t => T.t t * T.t x * (T.t t)⁻¹) := by
    simp only [←map_mul,←map_inv,mul_comm _ x,mul_inv_cancel_right]
    exact entries_const a _
  exact ⟨h x,by rw [←map_inv]; exact h x⁻¹⟩

theorem poly_many {ι : Type} (a : Weight r) (w : SplitPoints r K → ι → K)
    (hw : ∀ i, (fun t => w t i) ∈ rayAlg a) (p : MvPolynomial ι K) :
    (fun t => MvPolynomial.eval (w t) p) ∈ rayAlg a := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact const_mem a _
  | add p q hp hq => simp only [map_add]; exact (rayAlg a).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact (rayAlg a).mul_mem hp (hw i)

theorem extract_weights (T : TorusChart r H) (a : Weight r) (g : MatGroup n K)
    (hg : g ∈ aligned T a) (φ : SplitPoints r K →* SplitPoints r K)
    (hφ : ∀ t, g * T.t t * g⁻¹ = T.t (φ t)) :
    ∃ b : Weight r, ∀ t, φ t = t * coEval b (wtEval a t)⁻¹ := by
  let ψ := (MonoidHom.id (SplitPoints r K)) / φ
  have hc (t : SplitPoints r K) :
      T.t (ψ t) = T.t t * g * (T.t t)⁻¹ * g⁻¹ := by
    change T.t (t / φ t) = _
    rw [map_div,←hφ,div_eq_mul_inv]
    group
  have hr : rayEntries a (fun t => T.t (ψ t)) := by
    simp_rw [hc]
    exact entries_mul hg.1 (entries_const a _)
  have hi : rayEntries a (fun t => (T.t (ψ t))⁻¹) := by
    have e (t : SplitPoints r K) : (T.t (ψ t))⁻¹ = g * (T.t t * g⁻¹ * (T.t t)⁻¹) := by
      rw [hc]
      group
    simp_rw [e]
    exact entries_mul (entries_const a _) hg.2
  let χ (i : Fin r) : SplitPoints r K →* K :=
    { toFun := fun t => ((ψ t i):K)
      map_one' := by simp
      map_mul' := by intros; simp }
  have hx (i : Fin r) : (χ i : SplitPoints r K → K) ∈ rayAlg a := by
    obtain ⟨p,hp⟩ := T.inverse i
    let w := fun (t : SplitPoints r K) (b : MatrixSlot n) =>
      if b.1 then (T.t (ψ t)).val b.2.1 b.2.2 else ((T.t (ψ t))⁻¹).val b.2.1 b.2.2
    have he : (χ i : SplitPoints r K → K) = fun t => MvPolynomial.eval (w t) p :=
      funext fun t => (hp (ψ t)).symm
    rw [he]
    refine poly_many a w ?_ p
    rintro ⟨b,j,k⟩
    cases b
    · exact hi j k
    · exact hr j k
  choose b hb using fun i => hom_in_ray a (χ i) (hx i)
  refine ⟨b,fun t => ?_⟩
  have hψ : t / φ t = coEval b (wtEval a t) := by
    funext i
    exact Units.ext (DFunLike.congr_fun (hb i) t)
  rw [show coEval b (wtEval a t)⁻¹ = (coEval b (wtEval a t))⁻¹ from by
    funext i; exact inv_zpow _ _,←hψ]
  rw [inv_div,mul_comm,div_mul_cancel]

theorem finite_reflection (s : Finset (Weight r)) (a b : Weight r) (ha : a ≠ 0)
    (hs : ∀ v ∈ s, reflWeight a b v ∈ s)
    (ht : ∀ v ∈ s, ∃ u ∈ s, reflWeight a b u = v)
    (hn : ∃ v ∈ s, pairing v b ≠ 0) : pairing a b = 2 := by
  classical
  obtain ⟨v,hv,hv0⟩ := hn
  obtain ⟨w,hw,hmax⟩ := s.exists_max_image (fun w => (pairing w b)^2) ⟨v,hv⟩
  have hpos : 0 < (pairing w b)^2 := (sq_pos_of_ne_zero hv0).trans_le (hmax v hv)
  have hle := hmax _ (hs w hw)
  change pairing (reflWeight a b w) b ^ 2 ≤ pairing w b ^ 2 at hle
  rw [reflWeight,pair_sub_mul,show pairing w b - pairing w b * pairing a b =
    pairing w b * (1-pairing a b) by ring,mul_pow] at hle
  have hbd : (1-pairing a b)^2 ≤ 1 :=
    le_of_mul_le_mul_left (by rw [mul_one];exact hle) hpos
  have hn : pairing a b ≠ 1 := by
    intro h
    obtain ⟨u,_,rfl⟩ := ht v hv
    apply hv0
    rw [reflWeight,pair_sub_mul,h,mul_one,sub_self]
  have h0 : pairing a b ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    change a i ≠ 0 at hi
    let x := - (pairing v b * a i)
    have hx : x ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hv0 hi)
    let T := s.filter (fun w => pairing w b = pairing v b)
    obtain ⟨u,hu,hmax'⟩ := T.exists_max_image (fun w => x * w i)
      ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
    obtain ⟨hus,hue⟩ := Finset.mem_filter.mp hu
    have hh : reflWeight a b u ∈ T := by
      refine Finset.mem_filter.mpr ⟨hs _ hus,?_⟩
      rw [reflWeight,pair_sub_mul,h,mul_zero,sub_zero,hue]
    have hc : x * (u i - pairing u b * a i) ≤ x * u i := hmax' _ hh
    rw [hue,sub_eq_add_neg] at hc
    exact (sq_pos_of_ne_zero hx).not_ge (by
      change x * (u i + x) ≤ x * u i at hc
      nlinarith only [hc])
  have h1 : 0 ≤ pairing a b := by nlinarith
  have h2 : pairing a b ≤ 2 := by nlinarith
  omega

theorem coroot_formula [IsAlgClosed K] (T : TorusChart r H)
    (L : Subgroup (MatGroup n K)) (hL : L ≤ H) (a : Weight r) (ha : a ≠ 0)
    (g : MatGroup n K) (hg : g ∈ L) (hn : g ∉ T.t.range) (hu : g ∈ aligned T a)
    (hnorm : ∀ t, g * T.t t * g⁻¹ ∈ T.t.range) : ∃ b, pairing a b = 2 ∧ ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹) := by
  classical
  choose y hy using fun t => show ∃ y, T.t y = g * T.t t * g⁻¹ from hnorm t
  let φ : SplitPoints r K →* SplitPoints r K :=
    { toFun := y
      map_one' := T.injective (by rw [hy,map_one,mul_one,mul_inv_cancel])
      map_mul' := by
        intro t s
        apply T.injective
        rw [hy,map_mul,map_mul,hy,hy]
        group }
  have hφ (t : SplitPoints r K) : g * T.t t * g⁻¹ = T.t (φ t) := (hy t).symm
  obtain ⟨b,hb⟩ := extract_weights T a g hu φ hφ
  refine ⟨b,?_,fun t => (hφ t).trans (congrArg T.t (hb t))⟩
  obtain ⟨S,A,hA,hE⟩ := ST.decompose T
  let s := S.filter (fun v => A v ≠ 0)
  have hsum : ∑ i ∈ s, A i = 1 := by
    rw [←hA]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi he =>
      Classical.byContradiction fun h => he (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hmat (t : SplitPoints r K) : (T.t (φ t)).val * g.val = g.val * (T.t t).val := by
    have h : T.t (φ t) * g = g * T.t t := by rw [←hφ,inv_mul_cancel_right]
    exact congrArg Units.val h
  have coeff (i j : Weight r) (hi : i ∈ S) (hj : j ∈ S)
      (hij : A i * g.val * A j ≠ 0) : reflWeight a b i = j := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    change ST.ev (reflWeight a b i) t = ST.ev j t
    have hw : ST.ev (reflWeight a b i) t = ST.ev i (φ t) := by
      rw [hb]
      exact congrArg Units.val (wt_reflect a b i t)
    rw [hw]
    have he : ST.ev i (φ t) • (A i * g.val * A j) = ST.ev j t • (A i * g.val * A j) := by
      calc
        _ = A i * (T.t (φ t)).val * g.val * A j := by
          rw [(hE _ _ hi).2,smul_mul_assoc,smul_mul_assoc]
        _ = A i * g.val * ((T.t t).val * A j) := by
          rw [mul_assoc (A i) _ g.val,hmat,← mul_assoc (A i) g.val,mul_assoc]
        _ = _ := by rw [(hE _ _ hj).1,mul_smul_comm]
    exact (smul_eq_zero.mp (show (ST.ev i (φ t) - ST.ev j t) • (A i * g.val * A j) = 0
      by rw [sub_smul,he,sub_self])).resolve_right hij |> sub_eq_zero.mp
  refine finite_reflection s a b ha ?_ ?_ ?_
  · intro i hi
    obtain ⟨his,hine⟩ := Finset.mem_filter.mp hi
    have hw : ∃ j ∈ s, A i * g.val * A j ≠ 0 := by
      by_contra! h
      have hh : ∑ j ∈ s, A i * g.val * A j = 0 := Finset.sum_eq_zero h
      rw [← Finset.mul_sum,hsum,mul_one] at hh
      apply hine
      calc A i = A i * g.val * g.inv := by rw [mul_assoc,g.val_inv,mul_one]
           _ = 0 := by rw [hh,zero_mul]
    obtain ⟨j,hj,hij⟩ := hw
    rwa [coeff i j his (Finset.mem_filter.mp hj).1 hij]
  · intro j hj
    obtain ⟨hjs,hjne⟩ := Finset.mem_filter.mp hj
    have hw : ∃ i ∈ s, A i * g.val * A j ≠ 0 := by
      by_contra! h
      have hh : ∑ i ∈ s, A i * g.val * A j = 0 := Finset.sum_eq_zero h
      rw [← Finset.sum_mul,← Finset.sum_mul,hsum,one_mul] at hh
      apply hjne
      calc A j = g.inv * (g.val * A j) := by rw [←mul_assoc,g.inv_val,one_mul]
           _ = 0 := by rw [hh,mul_zero]
    obtain ⟨i,hi,hij⟩ := hw
    exact ⟨i,hi,coeff i j (Finset.mem_filter.mp hi).1 hjs hij⟩
  · by_contra! h
    apply hn
    apply T.maximal _ (hL hg)
    intro t
    have he : T.t (φ t) = T.t t := by
      apply Units.ext
      have eq : (T.t (φ t)).val * (∑ i ∈ s, A i) = (T.t t).val * (∑ i ∈ s, A i) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have his := (Finset.mem_filter.mp hi).1
        have hh : wtEval i (φ t) = wtEval i t := by
          rw [hb,←wt_reflect,reflWeight,h i hi,zero_smul,sub_zero]
        rw [(hE _ _ his).1,(hE _ _ his).1]
        simp only [ST.ev,hh]
      rwa [hsum,mul_one,mul_one] at eq
    have hh := hφ t
    rw [he] at hh
    exact mul_inv_eq_iff_eq_mul.mp hh

theorem coroot_normalized [IsAlgClosed K] (T : TorusChart r H)
    (L : Subgroup (MatGroup n K)) (hL : L ≤ H) (a : Weight r) (ha : a ≠ 0)
    (g : MatGroup n K) (hg : g ∈ L) (hn : g ∉ T.t.range) (hu : g ∈ aligned T a)
    (hnorm : ∀ t, g * T.t t * g⁻¹ ∈ T.t.range) : ∃ b, CorootIn T L a b := by
  obtain ⟨b,he,hr⟩ := coroot_formula T L hL a ha g hg hn hu hnorm
  exact ⟨b,he,g,hg,hr⟩

end
end FL
end

section
/-! Weight expansions of arbitrary finite-dimensional regular representations.
The matrix-coefficient assembly follows ST.decompose, with no faithfulness
or maximality imposed on the target representation. -/
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS ST
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

def torusMon (T : TorusChart r G) : SplitPoints r K →* G :=
  T.t.codRestrict G (fun t => T.inside ⟨t,rfl⟩)

def VWeight (T : TorusChart r G) (ρ : G →* Module.End K V)
    (a : Weight r) (v : V) : Prop :=
  ∀ t, ρ (torusMon T t) v = ST.ev a t • v

structure VSplit (T : TorusChart r G) (ρ : G →* Module.End K V) where
  S : Finset (Weight r)
  P : Weight r → Module.End K V
  total : (∑ a ∈ S, P a) = 1
  left : ∀ t, ∀ a ∈ S, ρ (torusMon T t) * P a = ST.ev a t • P a
  right : ∀ t, ∀ a ∈ S, P a * ρ (torusMon T t) = ST.ev a t • P a

def allChars (r : ℕ) (K : Type) [Field K] : Submonoid (SplitPoints r K → K) where
  carrier := Set.range (fun a : Weight r => (ST.ev a : SplitPoints r K → K))
  one_mem' := ⟨0,by funext t; simp [ST.ev,wtEval]⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,funext fun t => congrArg Units.val (PI.CQ.character_add a b t)⟩

def charAlg (r : ℕ) (K : Type) [Field K] : Subalgebra K (SplitPoints r K → K) :=
  Algebra.adjoin K (allChars r K : Set (SplitPoints r K → K))

theorem laurent_iff (f : SplitPoints r K → K) : LaurentCoord f ↔ f ∈ charAlg r K := by
  change LaurentCoord f ↔ f ∈ (charAlg r K).toSubmodule
  rw [charAlg,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  change LaurentCoord f ↔ f ∈ Submodule.span K (Set.range
    (fun a : Weight r => (ST.ev a : SplitPoints r K → K)))
  constructor
  · rintro ⟨s,c,h⟩
    have he : f = ∑ a ∈ s, c a • (ST.ev a : SplitPoints r K → K) := by
      funext t
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h t
    rw [he]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · intro h
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    refine ⟨c.support,c,fun t => ?_⟩
    simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem reg_torus (T : TorusChart r G) (f : G → K)
    (hf : RegOn (ST.coords G) f) : LaurentCoord (fun t => f (torusMon T t)) := by
  have h (i : PI.Slot n) :
      (fun t => ST.coords G (torusMon T t) i) ∈ charAlg r K := by
    rcases i with ⟨b,i,j⟩
    rw [← laurent_iff]
    cases b
    · change LaurentCoord fun t => ((T.t t)⁻¹).val i j
      obtain ⟨s,c,hc⟩ := T.regular i j
      change ∀ t, (T.t t).val i j = ∑ a ∈ s, c a * (wtEval a t : K) at hc
      let p := fun a : Weight r => -a
      refine ⟨s.image p,fun a => c (-a),fun t => ?_⟩
      change ((T.t t)⁻¹).val i j = _
      rw [←map_inv,hc t⁻¹,Finset.sum_image (show Set.InjOn p s from neg_injective.injOn)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [p,neg_neg,wtEval,Pi.neg_apply,Pi.inv_apply,inv_zpow,zpow_neg]
    exact T.regular i j
  obtain ⟨p,hp⟩ := hf
  rw [laurent_iff]
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact (charAlg _ _).algebraMap_mem _
  | add p q hp hq => simp only [map_add]; exact (charAlg _ _).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact (charAlg _ _).mul_mem hp (h i)

open Finset
variable [IsAlgClosed K]

theorem matrix_split {d : ℕ} (M : SplitPoints r K →* ST.WeightMatrix d K)
    (hr : ∀ i j, LaurentCoord fun t => M t i j) :
    ∃ s : Finset (Weight r), ∃ A : Weight r → ST.WeightMatrix d K,
      (∑ a ∈ s, A a) = 1 ∧
      ∀ t : SplitPoints r K, ∀ a ∈ s, M t * A a = ev a t • A a ∧
        A a * M t = ev a t • A a := by
  classical
  choose S c h using hr
  let s := (univ : Finset (Fin d × Fin d)).biUnion (fun p => S p.1 p.2)
  let A := fun a : Weight r => Matrix.of fun i j =>
    if a ∈ S i j then c i j a else 0
  have ht (t : SplitPoints r K) : M t = ∑ a ∈ s, ev a t • A a := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    refine (h i j t).trans ?_
    have hsub : S i j ⊆ s := fun b hb =>
      mem_biUnion.mpr ⟨(i,j),mem_univ _,hb⟩
    symm
    refine (sum_subset hsub ?_).symm.trans ?_
    · intro b _ hb
      simp [A,hb]
    · refine sum_congr rfl fun b hb => ?_
      simp [A,hb,ev,mul_comm]
  refine ⟨s,A,?_,?_⟩
  · simpa [ev,wtEval] using (ht 1).symm
  intro t
  have aux (u : SplitPoints r K) : M (t*u) = ∑ a ∈ s, ev a u • (ev a t • A a) := by
    rw [ht]
    refine sum_congr rfl fun a _ => ?_
    simp only [ev,wtEval,Pi.mul_apply,mul_zpow,prod_mul_distrib,Units.val_mul,smul_smul]
    rw [mul_comm]
  have l : ∀ a ∈ s, M t * A a = ev a t • A a := by
    apply ST.coeffs s (fun a => M t * A a) (fun a => ev a t • A a)
    intro u
    rw [← aux,map_mul,ht u,Finset.mul_sum]
    simp only [mul_smul_comm]
  have r' : ∀ a ∈ s, A a * M t = ev a t • A a := by
    apply ST.coeffs s (fun a => A a * M t) (fun a => ev a t • A a)
    intro u
    rw [← aux,mul_comm t u,map_mul,ht u,Finset.sum_mul]
    simp only [smul_mul_assoc]
  exact fun a ha => ⟨l a ha,r' a ha⟩

theorem split_rep [Module.Finite K V] (T : TorusChart r G)
    (ρ : G →* Module.End K V) (hr : Regular (ST.coords G) ρ) :
    Nonempty (VSplit T ρ) := by
  classical
  let b := Module.finBasis K V
  let e := LinearMap.toMatrixAlgEquiv b
  let M := e.toAlgHom.toMonoidHom.comp (ρ.comp (torusMon T))
  have h (i j) : LaurentCoord fun t => M t i j := by
    have h' := reg_torus T _ (hr (b j) (b.coord i)).1
    change LaurentCoord fun t => LinearMap.toMatrix b b (ρ (torusMon T t)) i j
    simp only [LinearMap.toMatrix_apply]
    exact h'
  obtain ⟨s,A,hA,hE⟩ := matrix_split M h
  refine ⟨s,fun a => e.symm (A a),?_,?_,?_⟩
  · rw [←map_sum,hA,map_one]
  · intro t a ha
    exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply];exact (hE t a ha).1)
  · intro t a ha
    exact e.injective (by rw [map_mul,map_smul,e.apply_symm_apply];exact (hE t a ha).2)

namespace VSplit
variable {T : TorusChart r G} {ρ : G →* Module.End K V} (D : VSplit T ρ)

omit [IsAlgClosed K] in
theorem apply_total (v : V) : ∑ a ∈ D.S, D.P a v = v := by
  rw [← LinearMap.sum_apply,D.total,one_apply_eq_self]

omit [IsAlgClosed K] in
theorem is_weight {a : Weight r} (ha : a ∈ D.S) (v : V) :
    VWeight T ρ a (D.P a v) := by
  intro t
  rw [←mul_apply_eq_comp,D.left t a ha,LinearMap.smul_apply]

omit [IsAlgClosed K] in
theorem decompose_action (v : V) (t : SplitPoints r K) :
    ρ (torusMon T t) v = ∑ a ∈ D.S, ST.ev a t • D.P a v := by
  conv_lhs => rw [← D.apply_total v,map_sum]
  exact Finset.sum_congr rfl fun a ha => D.is_weight ha v t

omit [IsAlgClosed K] in
theorem supported {v : V} (hv : v ≠ 0) : ∃ a ∈ D.S, D.P a v ≠ 0 := by
  by_contra! h
  exact hv ((D.apply_total v).symm.trans (Finset.sum_eq_zero h))

theorem project_eq {a b : Weight r} {v : V} (hv : VWeight T ρ a v)
    (hb : b ∈ D.S) (hne : D.P b v ≠ 0) : a = b := by
  apply PI.CQ.character_unique (K:=K)
  intro t
  have he : ST.ev a t • D.P b v = ST.ev b t • D.P b v := by
    rw [← map_smul,←hv t,←mul_apply_eq_comp,D.right t b hb,LinearMap.smul_apply]
  exact sub_eq_zero.mp ((smul_eq_zero.mp
    (show (ST.ev a t - ST.ev b t) • D.P b v = 0 by rw [sub_smul,he,sub_self])).resolve_right hne)

theorem project_self {a : Weight r} {v : V} (hv : VWeight T ρ a v) (hne : v ≠ 0) :
    a ∈ D.S ∧ D.P a v = v := by
  obtain ⟨b,hb,hp⟩ := D.supported hne
  obtain rfl := D.project_eq hv hb hp
  refine ⟨hb,?_⟩
  have hh := D.apply_total v
  rw [Finset.sum_eq_single_of_mem _ hb] at hh
  · exact hh
  · exact fun j hj ne => Classical.byContradiction fun h => ne (D.project_eq hv hj h).symm

omit [IsAlgClosed K] in
theorem fixed_weight {v : V} (hne : v ≠ 0)
    (hf : ∀ t, ∃ c : K, ρ (torusMon T t) v = c • v) :
    ∃ a ∈ D.S, VWeight T ρ a v := by
  obtain ⟨a,ha,hp⟩ := D.supported hne
  refine ⟨a,ha,fun t => ?_⟩
  obtain ⟨c,hc⟩ := hf t
  have he : c • D.P a v = ST.ev a t • D.P a v := by
    rw [← map_smul,←hc,←mul_apply_eq_comp,D.right t a ha,LinearMap.smul_apply]
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp
    (show (c - ST.ev a t) • D.P a v = 0 by rw [sub_smul,he,sub_self])).resolve_right hp)
  rwa [←eq]
end VSplit

end
end FL
end

section
/- SPDX-License-Identifier: Apache-2.0 -/
namespace FL
open MvPolynomial
noncomputable section

variable (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]

def ClosedCone (C : Set V) : Prop :=
  (∀ (a : K) v, v ∈ C → a • v ∈ C) ∧
  ∀ v : V, (∀ p : MvPolynomial (V →ₗ[K] K) K,
    (∀ w ∈ C, MvPolynomial.eval (fun l => l w) p = 0) →
      MvPolynomial.eval (fun l => l v) p = 0) → v ∈ C

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PI PI.SS ST Finset
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

/-- A separating integral cocharacter. The polynomial argument is the
first step of ST.separate, retaining the integral exponents. -/
theorem sep_height (s : Finset (Weight r)) :
    ∃ b : Weight r, Set.InjOn (fun a => pairing a b) (s : Set (Weight r)) := by
  classical
  let d := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  let l (a : Weight r) : MvPolynomial (Fin r) ℤ :=
    ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  have ev (a b : Weight r) : MvPolynomial.eval b (l a) = pairing a b := by
    simp [l,pairing]
  have li : Function.Injective l := by
    intro a b he
    funext i
    have eq := congrArg (MvPolynomial.eval (Pi.single i (1:ℤ))) he
    rw [ev,ev] at eq
    simpa [pairing,Pi.single_apply] using eq
  obtain ⟨b,hb⟩ : ∃ b : Weight r, ∀ p ∈ d, pairing p.1 b ≠ pairing p.2 b := by
    by_contra! bad
    have hz : ∏ p ∈ d, (l p.1 - l p.2) = 0 := by
      apply MvPolynomial.funext
      intro b
      obtain ⟨p,hp,h⟩ := bad b
      rw [map_zero,map_prod]
      exact prod_eq_zero hp (by rw [map_sub,ev,ev,h,sub_self])
    exact (prod_ne_zero_iff.mpr (fun p hp =>
      sub_ne_zero.mpr (li.ne (mem_filter.mp hp).2))) hz
  refine ⟨b,?_⟩
  intro a ha c hc he
  by_contra hn
  exact hb (a,c) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,hn⟩) he

theorem cone_curve_zero [Infinite K] (C : Set V) (hC : ClosedCone K C)
    (f : K → V) (hc : ∀ t, t ≠ 0 → f t ∈ C)
    (hf : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (f t) = p.eval t) :
    f 0 ∈ C := by
  choose p hp using hf
  apply hC.2
  intro q hq
  let P := MvPolynomial.aeval p q
  have eq (t : K) : P.eval t = MvPolynomial.eval (fun l => l (f t)) q := by
    let φ : Polynomial K →ₐ[K] K := Polynomial.aeval t
    have he : (fun l => φ (p l)) = (fun l => l (f t)) := funext fun l => (hp l t).symm
    change φ (MvPolynomial.aeval p q) = _
    rw [MvPolynomial.comp_aeval_apply,he,MvPolynomial.aeval_eq_eval]
  have hz : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
    intro t ht
    change P.eval t = Polynomial.eval t 0
    rw [eq,hq _ (hc _ ht.2),Polynomial.eval_zero]
  rw [← eq,hz,Polynomial.eval_zero]

namespace VSplit
variable {T : TorusChart r G} {ρ : G →* Module.End K V} (D : VSplit T ρ)

def contract (v : V) (a b : Weight r) (t : K) :=
  ∑ i ∈ D.S, t ^ (pairing a b - pairing i b).toNat • D.P i v

theorem contract_poly (v : V) (a b : Weight r) (l : V →ₗ[K] K) :
    ∃ p : Polynomial K, ∀ t, l (D.contract v a b t) = p.eval t := by
  refine ⟨∑ i ∈ D.S, Polynomial.X ^ (pairing a b - pairing i b).toNat *
    Polynomial.C (l (D.P i v)),fun t => ?_⟩
  simp only [contract,map_sum,map_smul,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,smul_eq_mul]

theorem contract_eq (v : V) (a b : Weight r)
    (h : ∀ i ∈ D.S, D.P i v ≠ 0 → i ≠ a → pairing i b < pairing a b) (t : Kˣ) :
    D.contract v a b t = (t ^ pairing a b : Kˣ).val •
      ρ (torusMon T (coEval b t⁻¹)) v := by
  rw [contract,D.decompose_action,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hn : D.P i v = 0
  · simp [hn]
  have hle : pairing i b ≤ pairing a b :=
    (eq_or_ne i a).elim (fun e => by rw [e]) (fun hne => (h i hi hn hne).le)
  rw [smul_smul,ST.ev,eval_pair,←Units.val_mul,inv_zpow,←zpow_sub,
    ←Int.toNat_of_nonneg (sub_nonneg.mpr hle),zpow_natCast,Units.val_pow_eq_pow_val]
  simp [max_eq_left (sub_nonneg.mpr hle)]

theorem contract_zero (v : V) (a b : Weight r) (ha : a ∈ D.S)
    (h : ∀ i ∈ D.S, D.P i v ≠ 0 → i ≠ a → pairing i b < pairing a b) :
    D.contract v a b 0 = D.P a v := by
  classical
  rw [contract,Finset.sum_eq_single_of_mem _ ha]
  · simp
  · intro i hi hn
    by_cases he : D.P i v = 0
    · simp [he]
    have hh := h i hi he hn
    have hne : 0 < (pairing a b - pairing i b).toNat := by omega
    rw [zero_pow hne.ne',zero_smul]

theorem highest [Infinite K] {C : Set V} (hC : ClosedCone K C)
    (hst : ∀ t, ∀ v ∈ C, ρ (torusMon T t) v ∈ C)
    (v : V) (hv : v ∈ C) (a b : Weight r) (ha : a ∈ D.S)
    (h : ∀ i ∈ D.S, D.P i v ≠ 0 → i ≠ a → pairing i b < pairing a b) : D.P a v ∈ C := by
  rw [← D.contract_zero v a b ha h]
  refine cone_curve_zero C hC _ ?_ (D.contract_poly v a b)
  intro t ht
  rw [show t = (Units.mk0 t ht).val from rfl,D.contract_eq v a b h]
  exact hC.1 _ _ (hst _ _ hv)

end VSplit

def FixWeights (T : TorusChart r G) (ρ : G →* Module.End K V) (C : Set V) : Set (Weight r) :=
  {a | ∃ v ∈ C, v ≠ 0 ∧ VWeight T ρ a v}

namespace VSplit
variable {T : TorusChart r G} {ρ : G →* Module.End K V} (D : VSplit T ρ)

def cloud (C : Set V) : Set (Weight r) := {a ∈ D.S | ∃ v ∈ C, D.P a v ≠ 0}

theorem fixed_cloud [IsAlgClosed K] (C : Set V) :
    FixWeights T ρ C ⊆ D.cloud C := by
  rintro a ⟨v,hv,hn,h⟩
  obtain ⟨ha,he⟩ := D.project_self h hn
  exact ⟨ha,v,hv,he.trans_ne hn⟩

theorem peak [Infinite K] {C : Set V} (hC : ClosedCone K C)
    (hn : ∃ v ∈ C, v ≠ 0) (hst : ∀ t, ∀ v ∈ C, ρ (torusMon T t) v ∈ C) :
    ∃ a b : Weight r, a ∈ FixWeights T ρ C ∧
      (∀ i ∈ D.cloud C, i ≠ a → pairing i b < pairing a b) ∧ ∀ v ∈ C, D.P a v ∈ C := by
  classical
  obtain ⟨v,hv,hne⟩ := hn
  obtain ⟨i,hi,hn⟩ := D.supported hne
  obtain ⟨b,hb⟩ := sep_height D.S
  let s := D.S.filter (fun j => ∃ v ∈ C, D.P j v ≠ 0)
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun x => pairing x b)
    ⟨i,mem_filter.mpr ⟨hi,v,hv,hn⟩⟩
  obtain ⟨has,u,hu,hnu⟩ := mem_filter.mp ha
  have high : ∀ i ∈ D.cloud C, i ≠ a → pairing i b < pairing a b :=
    fun j hj ne => lt_of_le_of_ne (hm j (mem_filter.mpr hj))
      (fun eq => ne (hb hj.1 has eq))
  have mem (v : V) (hv : v ∈ C) : D.P a v ∈ C := D.highest hC hst v hv a b has
    (fun j hj he => high j ⟨hj,v,hv,he⟩)
  exact ⟨a,b,⟨D.P a u,mem u hu,hnu,D.is_weight has _⟩,high,mem⟩

end VSplit

end
end FL
end
