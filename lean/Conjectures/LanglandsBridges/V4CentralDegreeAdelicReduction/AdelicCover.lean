import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.BoundedReduction
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Cocharacters
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Descent

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/AdelicCover.lean 09f7ef49359723b5ad0b30fea01949b8672c8646d56e077db7c2839f53946768
Modifications for this proof: renamed the overlapping C3, PI, RPar or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
open LocalGeo100
/-!
From the bounded matrix levels to the adelic cover.
We apply reduction to the inverse matrix. The finite alignment factors can
be absorbed in a compact set, and the rational and diagonal factors descend
at every place. The short restricted-product compactness argument is shared
with our V4AdelicParabolicCompactRepresentatives proof.
-/

section
namespace SieD
noncomputable section
open TMA
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3Integral100
open Matrix.GeneralLinearGroup
open SatakeData InnerTransport.Pure.Reduction
variable {F : Type} [Field F] {n r : ℕ}
variable {σ : G F →* Equiv.Perm (Fin n)} {c : MatGroup n (B F)}
variable {H : GroupModel F n} {S : Set (MvPolynomial (MatrixSlot n) ℤ)}
variable {w : Fin n → Lattice r} {b : Lattice r}

theorem point_at (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    {L : ∀ v, Subgroup (MatGroup n (E (V v)))} {K : ∀ v, Subgroup (L v)}
    (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hM : ∀ {T : Type} [Field T] [Algebra F T] (i : B F →ₐ[F] T) (x : MatGroup n T),
      x ∈ H.points T ↔ ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹))
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j,
      g.val.val i j ∈ O (V v) ∧ g.val.inv i j ∈ O (V v))
    (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x, x ∈ Q ↔ ∃ y, RadA.desc σ y ∧
      ∀ v i j, (x v).val.val i j = coeV (V v) (y i j))
    (q : MatGroup n F) (hq : q ∈ H.points F) :
    ∃ u ∈ Q, ∀ v, (u v).val = SieD.changeBasis c v (V v) (hv v) (atLocal v q) := by
  let f := algebraMap F (B F)
  let z := c * map f q * c⁻¹
  have hz : ICv.good S z := by
    have hq' : map f q ∈ H.geom := (modelBaseChange H (Algebra.ofId F (B F)) q).mpr hq
    have hh := (hM (AlgHom.id F (B F)) _).mp hq'
    change ICv.good S (map (RingHom.id _) c * map f q * (map (RingHom.id _) c)⁻¹) at hh
    rwa [InnerFormsIntegral100.id_map] at hh
  have hd : RadA.desc σ z.val :=
    (RadA.fix_eq _).mp ((rational_iff hs hc _).mpr ⟨q.val,rfl⟩)
  let u : ∀ v, L v := fun v => ⟨map (coeV (V v)) z,
    (hl v _).mpr ⟨ICv.go _ hz,subset_closure ⟨z.val,hd,fun _ _ => rfl⟩⟩⟩
  have hu : ∀ᶠ v in Filter.cofinite, u v ∈ K v := by
    filter_upwards [eReg (ZMod p) V hv z.val,eReg (ZMod p) V hv z.inv] with v h₁ h₂
    exact (hk v _).mpr fun i j => ⟨h₁ i j,h₂ i j⟩
  exact ⟨⟨u,hu⟩,(hQ _).mpr ⟨z.val,hd,fun _ _ _ => rfl⟩,
    fun v => (change_at c v (V v) (hv v) q).symm⟩

theorem step_at (V : Place F → ValuationSubring (B F))
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    {L : ∀ v, Subgroup (MatGroup n (E (V v)))} {K : ∀ v, Subgroup (L v)}
    {v₀ : Place F} {s : Fˣ} {t : USieg.Ad K}
    (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    (hb : ∀ g i, grade w b (σ g i) = grade w b i)
    (ht : USieg.step w v₀ s (-b) t) (v : Place F) :
    (t v).val = SieD.changeBasis c v (V v) (hv v)
      (scaled v₀ (fun i => s ^ grade w b i) v) := by
  classical
  by_cases h : v = v₀
  · subst v
    let f := algebraMap F (B F)
    let T := torus (fun i => s ^ grade w b i)
    have he : c * map f T = map f T * c := by
      have hv : (map f T).val = Matrix.diagonal (fun i => f (s ^ grade w b i).val) := by
        ext i j
        change f ((Matrix.diagonal (fun k => (s ^ grade w b k).val)) i j) = _
        by_cases hi : i = j <;> simp [hi]
      apply Units.ext
      rw [Units.val_mul,Units.val_mul,hv]
      ext i j
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
      by_cases h0 : c.val i j = 0
      · rw [h0,zero_mul,mul_zero]
      obtain ⟨g,hg⟩ := hcs i j h0
      rw [←hg,hb,mul_comm]
    rw [scaled,ite_eq_left rfl,change_at]
    change (t v₀).val = map (coeV (V v₀)) (c * map f T * c⁻¹)
    rw [he,mul_inv_cancel_right]
    apply Units.ext
    rw [ht.2]
    ext i j
    change _ = coeV (V v₀) (f ((Matrix.diagonal (fun k => (s ^ grade w b k).val)) i j))
    by_cases hi : i = j <;> simp [hi,USieg.grade_neg',emb,f]
  · rw [ht.1 v h,scaled,ite_eq_right h,map_one]
    rfl

end
end SieD
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}

theorem rat_descent (hs : ∀ i j, IsSeparable F (c.val i j))
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hG : ∀ x, x ∈ H.geom ↔ c * x * c⁻¹ ∈ G)
    (y : MatGroup n (TMA.B F)) (hy : y ∈ G) (hr : RParIntegral100.rationalPt σ y.val) :
    ∃ Y ∈ H.points F, y = c * base Y * c⁻¹ := by
  have hd : RadA.desc σ y.val := by
    refine ⟨hr.1,fun g i j => ?_⟩
    exact (congrArg (fun x : Matrix (Fin n) (Fin n) (TMA.B F) => x (σ g i) (σ g j))
      (hr.2 g).symm).trans (RParIntegral100.Roots.ga_idx g y.val i j)
  obtain ⟨z,hz⟩ := (SieD.rational_iff hs hc y.val).mp ((RadA.fix_eq _).mpr hd)
  have hn : z.det ≠ 0 := by
    intro he
    have h := y.det_ne_zero
    rw [hz,Matrix.det_mul,Matrix.det_mul,←RingHom.map_det,he,map_zero,mul_zero,zero_mul] at h
    exact h rfl
  let Y := Matrix.GeneralLinearGroup.mkOfDetNeZero z hn
  have hey : y = c * base Y * c⁻¹ := Units.ext hz
  refine ⟨Y,?_,hey⟩
  apply (modelBaseChange H (Algebra.ofId F (TMA.B F)) _).mp
  exact (hG (base Y)).mpr (hey ▸ hy)

theorem base_inj : Function.Injective (base (F := F) (n := n)) := by
  intro x y e
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (algebraMap F (TMA.B F)).injective
    (congrArg (fun z : MatGroup n (TMA.B F) => z.val i j) e)

theorem dpow (e : Fin n → ℤ) (t : Fˣ) :
    base (torus (power t e)) = torus (power (Units.map (algebraMap F (TMA.B F)) t) e) := by
  unfold base power
  rw [PIIntegral100.CQ.torus_map]
  simp only [map_zpow]
  rfl

theorem c_comm (hc : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    (e : Fin n → ℤ) (he : ∀ g i, e (σ g i) = e i) (t : (TMA.B F)ˣ) :
    c * torus (power t e) = torus (power t e) * c := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,PIIntegral100.CQ.torus_val]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : c.val i j = 0
  · rw [h,zero_mul,mul_zero]
  obtain ⟨g,rfl⟩ := hc i j h
  unfold power
  rw [he,mul_comm]

theorem align_step (hc : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    (e f : Fin n → ℤ) (hf : ∀ g i, f (σ g i) = f i)
    (W : MatGroup n F) (h : RParIntegral100.Aligns f e (c * base W).val) (s : Fˣ) :
    W * torus (power s e) = torus (power s f) * W := by
  apply base_inj
  rw [map_mul,map_mul,dpow,dpow]
  let t := Units.map (algebraMap F (TMA.B F)).toMonoidHom s
  have he : (c * base W) * torus (power t e) * (c * base W)⁻¹ = torus (power t f) := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,Matrix.GeneralLinearGroup.coe_inv]
    exact h t
  have hh := (mul_inv_eq_iff_eq_mul.mp he)
  apply mul_left_cancel (a := c)
  rw [← mul_assoc,←mul_assoc,c_comm hc f hf,mul_assoc (torus _)]
  exact hh

theorem cols_base (hs : ∀ i j, IsSeparable F (c.val i j))
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (U : MatGroup n F) :
    (∀ i j, IsSeparable F ((c * base U).val i j)) ∧
    ∀ g i j, (c * base U).val (σ g i) j = g ((c * base U).val i j) := by
  rw [Units.val_mul]
  refine ⟨SieD.sep_mul hs ?_,?_⟩
  · intro i j
    exact isSeparable_algebraMap (K := TMA.B F) (U.val i j)
  intro g i j
  simp only [Matrix.mul_apply,base,Matrix.GeneralLinearGroup.map_apply,hc,map_sum,map_mul,
    AlgEquiv.commutes]

theorem split_geom (hG : ∀ x, x ∈ H.geom ↔ c * x * c⁻¹ ∈ G)
    (U : MatGroup n F) (e : Fin n → ℤ)
    (h : ∀ t : (TMA.B F)ˣ, base U * torus (power t e) * (base U)⁻¹ ∈ H.geom) :
    ∀ t : (TMA.B F)ˣ, WC.ad (c*base U).val (pt e t) ∈ mats G := by
  intro t
  refine ⟨c * base U * torus (power t e) * (c * base U)⁻¹,?_,?_⟩
  · rw [mul_inv_rev,mul_assoc c,← mul_assoc,mul_assoc c]
    simpa only [mul_assoc] using (hG _).mp (h t)
  rw [Units.val_mul,Units.val_mul,Matrix.GeneralLinearGroup.coe_inv]
  rfl

end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData

open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}

theorem rotations (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hp : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, SatakeData.pairing d.1 h ≠ 0)
    (hs : ∀ i j, IsSeparable F (c.val i j))
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    (hH : ∀ x, x ∈ H.geom ↔ c * x * c⁻¹ ∈ G)
    (U : MatGroup n F) :
    ∃ L : Set (MatGroup n F), L.Finite ∧
    ∀ e : Fin n → ℤ, (∀ t : (TMA.B F)ˣ, base U * torus (power t e) * (base U)⁻¹ ∈ H.geom) →
      ∃ W ∈ L, ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
      U * W⁻¹ ∈ H.points F ∧ ∀ s : Fˣ, W * torus (power s e) = torus (power s (grade w a)) * W := by
  obtain ⟨hs',hc'⟩ := cols_base hs hc U
  obtain ⟨Z,hZ,hZ',hz⟩ := USieg.conj_finite p hG hm ho hp hreg (c * base U) hs' hc'
  have : Finite ↥Z := hZ
  choose Y hY hy using fun z : Z => rat_descent hs hc hH z.val
    (hZ' z.val z.property).1 (hZ' z.val z.property).2
  refine ⟨Set.range (fun z => Y z * U),Set.finite_range _,?_⟩
  intro e he
  obtain ⟨z,hz,a,ha,hal⟩ := hz e (split_geom hH U e he)
  let i : Z := ⟨z,hz⟩
  refine ⟨Y i * U,Set.mem_range_self i,a,ha,?_,align_step hcs e _ ha _ ?_⟩
  · rw [mul_inv_rev,mul_inv_cancel_left]
    exact Subgroup.inv_mem _ (hY i)
  have heq : c * base (Y i * U) = z * (c * base U) := by
    change _ = i.val * _
    rw [hy i,map_mul,mul_assoc (c * base (Y i)),inv_mul_cancel_left,mul_assoc]
  rw [heq,Units.val_mul]
  exact hal

theorem at_integral (hf : IntegralAway F) (U : MatGroup n F) :
    ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite, atLocal v U ∈ integralGL (LocalIntegers v) n := by
  have h (x : MatGroup n F) :
      ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite, ∀ i j, (atLocal v x).val i j ∈ LocalIntegers v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hf (x.val i j)
  filter_upwards [h U,h U⁻¹] with v hv hw
  exact ⟨hv,by rw [← map_inv]; exact hw⟩

theorem away (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] : IntegralAway F := by
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨t,ht,hf,hs⟩ := Parameter.coordinate k F
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hf hs
  exact Scalar.almost k

theorem shifted_tail (hf : IntegralAway F) (C : CompactLevel F n)
    (B : Set (MatGroup n F)) (hb : B.Finite) :
    ∃ C' : CompactLevel F n, ∀ v : ResearchSupport.Defs.Ramanujan.Place F, ∀ x ∈ C.C v, ∀ W ∈ B,
      x * atLocal v W⁻¹ ∈ C'.C v := by
  have : Finite ↥B := hb
  let f (v : ResearchSupport.Defs.Ramanujan.Place F) (y : ↥B) := atLocal v y.val⁻¹
  refine ⟨⟨fun v => C.C v * Set.range (f v),
    fun v => (C.compact v).mul (Set.finite_range _).isCompact,?_⟩,
    fun v x hx y hy => Set.mul_mem_mul hx (Set.mem_range.mpr ⟨⟨y,hy⟩,rfl⟩)⟩
  have hi : ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite, ∀ w : ↥B, f v w ∈ integralGL (LocalIntegers v) n :=
    eventually_all.mpr fun w => at_integral hf w.val⁻¹
  filter_upwards [hi,C.integral] with v hv hw
  rintro y hy
  obtain ⟨x,hx,_,⟨u,rfl⟩,rfl⟩ := Set.mem_mul.mp hy
  exact Subgroup.mul_mem _ (hw hx) (hv u)

theorem move_step (v w₀ : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) (e d : Fin n → ℤ) (U W A : MatGroup n F)
    (hw : W * torus (power s e) = torus (power s d) * W) (b : MatGroup n (LocalField v)) :
    b * atLocal v (A * U) * scaled w₀ (power s e) v * atLocal v W⁻¹ =
      b * atLocal v (A * (U * W⁻¹)) * scaled w₀ (power s d) v := by
  rw [mul_assoc (b * _)]
  have he : scaled w₀ (power s e) v * atLocal v W⁻¹ =
      atLocal v W⁻¹ * scaled w₀ (power s d) v := by
    by_cases h : v = w₀
    · rw [scaled,scaled,ite_eq_left h,ite_eq_left h,← map_mul,← map_mul]
      apply congrArg (atLocal v)
      rw [mul_inv_eq_iff_eq_mul,mul_assoc,←hw,inv_mul_cancel_left]
    rw [scaled,scaled,ite_eq_right h,ite_eq_right h,one_mul,mul_one]
  rw [he,←mul_assoc,←mul_assoc A, map_mul (atLocal v) (A * U),mul_assoc b]

end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData
open Matrix.GeneralLinearGroup
open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}

def diagBounds (H : GroupModel F n) (σ : TMA.G F →* Equiv.Perm (Fin n)) (w : Fin n → Lattice r)
    (v₀ : ResearchSupport.Defs.Ramanujan.Place F) (s : Fˣ) (C : CompactLevel F n) : Prop :=
  ∀ b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v), (∀ v, b v ∈ H.localPoints v) →
    (∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) →
    ∃ q ∈ H.points F, ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
      fits b v₀ s (grade w a) C q

theorem diag_chart (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hp : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, SatakeData.pairing d.1 h ≠ 0)
    (hs : ∀ i j, IsSeparable F (c.val i j))
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
    (hH : ∀ x, x ∈ H.geom ↔ c * x * c⁻¹ ∈ G)
    (hr : GeomReductive H.geom) :
    ∃ v₀ : ResearchSupport.Defs.Ramanujan.Place F, ∃ s : Fˣ, (s⁻¹).val ∉ v₀.val ∧
      ∃ C : CompactLevel F n, diagBounds H σ w v₀ s C := by
  obtain ⟨v₀,s,hs₀,C,B,hB,hC⟩ := field_cover (ZMod p) F H hr
  have : Finite ↥B := hB
  choose L hL hr' using fun U : B => rotations p hG hm ho hp hreg hs hc hcs hH U.val
  obtain ⟨C',hC'⟩ := shifted_tail (away p) C (⋃ U, L U) (Set.finite_iUnion hL)
  refine ⟨v₀,s,hs₀,C',fun b hb hb' => ?_⟩
  obtain ⟨U,hU,A,hA,e,he,hfit⟩ := hC b hb hb'
  obtain ⟨W,hW,a,ha,hg,heq⟩ := hr' ⟨U,hU⟩ e he
  refine ⟨A * (U * W⁻¹),Subgroup.mul_mem _ hA hg,a,ha,fun v => ?_⟩
  have hv := hC' v _ (hfit v) W (Set.mem_iUnion.mpr ⟨⟨U,hU⟩,hW⟩)
  rwa [move_step v v₀ s e _ U W A (heq s)] at hv

end ULevel
end
end

section
namespace ULevel
open Filter

theorem closedBoxCompact {P : Type} (Y : P → Type) [∀ v, TopologicalSpace (Y v)]
    (K C : ∀ v, Set (Y v)) (good : Set P) (hg : goodᶜ.Finite)
    (hc : ∀ v, IsCompact (C v)) (he : ∀ v ∈ good, C v = K v) :
    IsCompact {x : RestrictedProduct Y K cofinite | ∀ v, x v ∈ C v} := by
  let _ : ∀ v, CompactSpace ↥(C v) := fun v => isCompact_iff_compactSpace.mp (hc v)
  have h : cofinite ≤ principal good := le_principal_iff.mpr (mem_cofinite.mpr hg)
  let f : (∀ v, ↥(C v)) → RestrictedProduct Y K (principal good) :=
    fun x => ⟨fun v => (x v).val, eventually_principal.mpr fun v hv => by
      rw [← he v hv]
      exact (x v).property⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro v
    exact continuous_subtype_val.comp (continuous_apply v)
  have e : {x : RestrictedProduct Y K cofinite | ∀ v, x v ∈ C v} =
      Set.range (RestrictedProduct.inclusion Y K h ∘ f) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun v => ⟨x v, hx v⟩, rfl⟩
    · rintro ⟨y,rfl⟩ v
      exact (y v).property
  rw [e]
  exact isCompact_range ((RestrictedProduct.continuous_inclusion h).comp hf)

end ULevel
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData
open Matrix.GeneralLinearGroup
open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}

variable {V : ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (TMA.B F)}
    {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}

theorem local_eq (hl : USieg.Local S σ V L) (v : ResearchSupport.Defs.Ramanujan.Place F) (x : MatGroup n (TMA.E (V v))) :
    x ∈ L v ↔ ICv.good S x ∧ x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV (V v))) := by
  refine (hl v x).trans ?_
  apply and_congr_right
  intro _
  apply Iff.of_eq
  apply congrArg (fun s => x.val ∈ closure s)
  ext y
  apply exists_congr
  intro u
  exact and_congr (RadA.fix_eq _).symm Matrix.ext_iff

theorem loc_cl (hl : USieg.Local S σ V L) (v : ResearchSupport.Defs.Ramanujan.Place F) :
    IsClosed (L v : Set (MatGroup n (TMA.E (V v)))) := by
  rw [show (L v : Set (MatGroup n (TMA.E (V v)))) = {x | ICv.good S x} ∩
    {x | x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV (V v)))} from Set.ext (local_eq hl v)]
  exact (ICv.cl S).inter (isClosed_closure.preimage Units.continuous_val)

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
include p

theorem lift_inv
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hM : ∀ {T : Type} [Field T] [Algebra F T] (i : TMA.B F →ₐ[F] T) (x : MatGroup n T),
      x ∈ H.points T ↔ ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹))
    (x : USieg.Ad K) :
    ∃ b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v), (∀ v, b v ∈ H.localPoints v) ∧
      (∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) ∧
      ∀ v, SieD.changeBasis c v (V v) (hv v) (b v) = ((x⁻¹) v).val := by
  choose b hb he using fun v => SieD.change_surj v (V v) (hv v) hs hc hM
    (local_eq hl v) (LocalGeo100.compact_localIntegers (ZMod p) v) _ (((x⁻¹) v).property)
  refine ⟨b,hb,?_,he⟩
  filter_upwards [SieD.change_integral c p V hv,(x⁻¹).property] with v h hv'
  rw [h,he]
  have hg := (hk v _).mp hv'
  exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩

theorem compact_inv (c : MatGroup n (TMA.B F))
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hK : ∀ v, IsCompact (K v : Set (L v))) (C : CompactLevel F n) :
    ∃ B : Set (USieg.Ad K), IsCompact B ∧ ∀ y : USieg.Ad K,
      (∀ v, ∃ z ∈ C.C v, ((y⁻¹) v).val = SieD.changeBasis c v (V v) (hv v) z) → y ∈ B := by
  let good := {v | C.C v ⊆ integralGL (LocalIntegers v) n ∧
      ∀ z, z ∈ integralGL (LocalIntegers v) n ↔
        TMA.intPair (TMA.O (V v)) (SieD.changeBasis c v (V v) (hv v) z)}
  have hg : goodᶜ.Finite :=
    mem_cofinite.mp (C.integral.and (SieD.change_integral c p V hv))
  let A (v : ResearchSupport.Defs.Ramanujan.Place F) : Set (L v) := if v ∈ good then (K v : Set (L v)) else
    Subtype.val ⁻¹' ((fun z => (SieD.changeBasis c v (V v) (hv v) z)⁻¹) '' C.C v)
  have ha (v) : IsCompact (A v) := by
    unfold A
    split
    · exact hK v
    exact (loc_cl hl v).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((C.compact v).image (SieD.change_cont c v (V v) (hv v)).inv)
  refine ⟨_,ULevel.closedBoxCompact (fun v => ↥(L v)) (fun v => (K v : Set (L v)))
    A good hg ha (fun v h => by simp only [A,ite_eq_left h]),?_⟩
  intro y hy v
  obtain ⟨z,hz,he⟩ := hy v
  unfold A
  split
  · rename_i h
    have hi := (h.2 z).mp (h.1 hz)
    rw [← he] at hi
    have hi' : ((y⁻¹) v) ∈ K v := (hk v _).mpr fun i j => ⟨hi.1 i j,hi.2 i j⟩
    exact (K v).inv_mem_iff.mp hi'
  exact ⟨z,hz,by dsimp only; rw [←he]; change ((y v).val⁻¹)⁻¹ = (y v).val; rw [inv_inv]⟩
end ULevel
end
end

section
noncomputable section
open Filter GRSingle ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open InnerTransport.Pure InnerTransport.Pure.Reduction SatakeData
open Matrix.GeneralLinearGroup
open scoped Classical Pointwise
namespace ULevel
variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {H : GroupModel F n} {c : MatGroup n (TMA.B F)}

variable {V : ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (TMA.B F)}
    {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}

set_option maxHeartbeats 1500000 in
theorem siegelRaw (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hp : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, SatakeData.pairing d.1 h ≠ 0)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hK : ∀ v, IsCompact (K v : Set (L v))) (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x, x ∈ Q ↔ ∃ y, RadA.desc σ y ∧
      ∀ v i j, (x v).val.val i j = TMA.coeV (V v) (y i j)) :
    ∃ v₀ : ResearchSupport.Defs.Ramanujan.Place F, ∃ s : Fˣ, (s⁻¹).val ∉ v₀.val ∧ ∃ C : Set (USieg.Ad K), IsCompact C ∧
    ∀ x : USieg.Ad K, ∃ q ∈ Q, ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
      ∃ t : USieg.Ad K, USieg.step w v₀ s a t ∧ ∃ y ∈ C, x = q*t*y := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨c,hs,hc,hcs⟩ := SieD.basis p σ ho
  obtain ⟨H,hr,he,hM⟩ := SieD.model p hG hm hp hs hc
  obtain ⟨v₀,s,hs₀,C,hC⟩ := diag_chart p hG hm ho hp hreg hs hc hcs he hr
  obtain ⟨B,hB,hb⟩ := compact_inv p c hv hl hk hK C
  refine ⟨v₀,s,hs₀,B,hB,fun x => ?_⟩
  obtain ⟨b,hbl,hbi,hbe⟩ := lift_inv p hv hl hk hs hc hM x
  obtain ⟨q,hq,a,ha,hfits⟩ := hC b hbl hbi
  obtain ⟨u,hu,hu'⟩ := SieD.point_at p V hv hs hc hM hl hk Q hQ q hq
  have ha' : ∀ g i, grade w (-a) (σ g i) = grade w (-a) i := by
    intro g i
    rw [USieg.grade_neg',USieg.grade_neg',ha]
  obtain ⟨t,ht⟩ := USieg.step_exists hG hm hl K v₀ s (-a) ha'
  refine ⟨u,hu,-a,ha',t,ht,(u*t)⁻¹*x,hb _ ?_,by rw [mul_inv_cancel_left]⟩
  intro v
  refine ⟨_,hfits v,?_⟩
  rw [mul_inv_rev,inv_inv,map_mul,map_mul,hbe]
  change ((x⁻¹) v).val * ((u v).val * (t v).val) = _
  rw [hu' v,SieD.step_at V hv hcs ha ht v,mul_assoc]
  rfl
end ULevel
end
end
