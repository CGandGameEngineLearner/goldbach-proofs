import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.LocalGeometry
import Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa.Geometry
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.ClosedOrbits
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Envelope
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.RadicalBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/Cocharacters.lean 58bf342d59746e59b4d507d45c30be68c0ab39e959afcbdc9209000510f81683
Modifications for this proof: renamed the overlapping C3, PI, RPar or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
open LocalGeo100
/-!
Rational alignment of cocharacters and the central factor.
The starting rational parabolic lemmas below are adapted from the registered
V4RationalParabolicRadicalConjugacy. Its full imports and the arithmetic
model use different declarations for the same matrix coordinates.
We use the common matrix conventions here, prove rationality of the
aligning element, and use finite order patterns to obtain a finite family.
-/

section
/- Adapted from the public V4RationalParabolicRadicalConjugacy, sections Radical, Descent and Lin. -/
namespace RParIntegral100
noncomputable section
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC LiuWeyl.WN
open Matrix Filter
variable {k : Type} [Field k] {n r : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}

section Radical
variable {x y : M k n} {m : ℤ}

def deep (w : Fin n → ℤ) (m : ℤ) (x : M k n) := High w m (x-1)

def layer (w : Fin n → ℤ) (m : ℤ) (x : M k n) : M k n :=
  Matrix.of fun i j => if w i - w j = m then x i j else 0

lemma layer_eq (hm : 0 < m) (i j : Fin n) :
    layer w m 1 i j = (0 : M k n) i j := by
  by_cases h : i = j
  · subst j; simp [layer, hm.ne]
  · simp [layer,h]

lemma layer_one (hm : 0 < m) : layer w m (1 : M k n) = 0 := by
  ext i j; exact layer_eq hm i j

lemma deep_one : deep w m (1 : M k n) := by
  intro i j hij
  rw [sub_self, Matrix.zero_apply]

lemma deep.entry (hx : deep w m x) {i j} (h : w i - w j < m) :
    x i j = (1 : M k n) i j := by
  simpa only [Matrix.sub_apply, sub_eq_zero] using hx i j h

lemma deep.of_entry (h : ∀ i j, w i - w j < m → x i j = (1 : M k n) i j) :
    deep w m x := by
  intro i j hij
  rw [Matrix.sub_apply,h i j hij,sub_self]

lemma deep.hi (hx : deep w m x) (hm : 0 < m) : High w 0 x := by
  intro i j hij
  rw [hx.entry (hij.trans hm),one_apply_ne]
  exact fun e => (ne_of_lt (sub_neg.mp hij)) (congrArg w e)

lemma deep.lo (hx : deep w m x) (hm : 0 < m) : Lower (-w) x := by
  intro i j hij
  simp only [Pi.neg_apply] at hij
  exact hx.entry (by omega)

lemma deep.zero (hm : 0 < m) (hx : deep w m x) (h : layer w m x = 0) : deep w (m+1) x := by
  intro i j hij
  by_cases hv : w i - w j = m
  · have := congrArg (fun z : M k n => z i j) h
    simp [layer,hv] at this
    rw [Matrix.sub_apply, this, one_apply_ne, sub_zero]
    intro e; subst j
    omega
  · exact hx _ _ (by omega)

lemma deep.prod (hx : deep w m x) (hy : deep w m y) (hm : 0 < m) :
    deep w m (x*y) ∧ layer w m (x*y) = layer w m x + layer w m y := by
  have p (i j : Fin n) (hij : w i - w j ≤ m) :
      (x*y) i j = x i j + y i j - (1 : M k n) i j := by
    have he : ((x-1)*(y-1)) i j = 0 := High.mul (a := m) (b := m) hx hy i j (by omega)
    rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply] at he
    linear_combination he
  constructor
  · apply deep.of_entry
    intro i j hij
    rw [p i j hij.le,hx.entry hij,hy.entry hij,add_sub_cancel_right]
  · ext i j
    by_cases he : w i - w j = m
    · have hn : i ≠ j := by intro h; subst j; omega
      simp [layer,he,p i j he.le, one_apply_ne hn]
    · simp [layer, he]

lemma deep.inv (hx : deep w m x) (hm : 0 < m) : deep w m x⁻¹ := by
  have hu := (hx.lo hm).unit
  have hh := High.mul (a := m) (b := 0) hx ((hx.hi hm).inv hu)
  rw [add_zero, sub_mul, one_mul, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)] at hh
  intro i j hij
  rw [Matrix.sub_apply,sub_eq_zero]
  exact (sub_eq_zero.mp (by simpa only [Matrix.sub_apply] using hh i j hij)).symm

lemma deep.lyInv (hx : deep w m x) (hm : 0 < m) :
    layer w m x⁻¹ = -layer w m x := by
  have h := (hx.prod (hx.inv hm) hm).2
  rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hx.lo hm).unit),layer_one hm] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma deep.scale (hx : deep w m x) (t : kˣ) :
    deep w m (ad (pt w t) x) ∧
      layer w m (ad (pt w t) x) = (((t ^ m : kˣ) : k)) • layer w m x := by
  constructor
  · apply deep.of_entry
    intro i j hij
    rw [ad, WY.Cycle.tor_conj_entry, hx.entry hij]
    by_cases he : i = j
    · subst j; simp
    · simp [he]
  · ext i j
    by_cases he : w i - w j = m <;>
      simp [layer,ad,WY.Cycle.tor_conj_entry,he]
end Radical

section Descent
variable {F : Type} [Field F] [Algebra F k] {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}

def ga (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (g : k ≃ₐ[F] k) :
    M k n ≃+* M k n :=
  (RingEquiv.mapMatrix g.toRingEquiv).trans (Matrix.reindexRingEquiv k (σ g))

lemma ga_apply (g : k ≃ₐ[F] k) (x : M k n) (i j) :
    ga σ g x i j = g (x (σ g⁻¹ i) (σ g⁻¹ j)) := by
  rw [map_inv]; rfl

lemma ga_one (x : M k n) : ga σ 1 x = x := by
  ext; simp [ga_apply]

lemma ga_mul (g h : k ≃ₐ[F] k) (x : M k n) : ga σ (g*h) x = ga σ g (ga σ h x) := by
  ext; simp [ga_apply,AlgEquiv.mul_apply]

lemma ga_smul (g : k ≃ₐ[F] k) (t : k) (x : M k n) :
    ga σ g (t • x) = g t • ga σ g x := by
  ext; simp [ga_apply]

lemma ga_layer (hw : ∀ g i, w (σ g i) = w i)
    (g : k ≃ₐ[F] k) (x : M k n) (m : ℤ) :
    ga σ g (layer w m x) = layer w m (ga σ g x) := by
  ext; simp only [ga_apply,layer,of_apply,hw]; split <;> simp

lemma ga_deep (hw : ∀ g i, w (σ g i) = w i)
    (g : k ≃ₐ[F] k) {x : M k n} {m : ℤ} (hx : deep w m x) :
    deep w m (ga σ g x) := by
  intro i j hij
  rw [← map_one (ga σ g),← map_sub,ga_apply]
  rw [hx _ _ (by simpa only [hw] using hij),map_zero]

structure Frame (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (G : Set (M k n)) (w : Fin n → ℤ) : Prop where
  grp : GroupData G
  co : WY.co G w
  deg : ∀ g i, w (σ g i) = w i
  stable : ∀ g, ∀ x ∈ G, ga σ g x ∈ G
  op : IsOpen (σ.ker : Set (k ≃ₐ[F] k))

abbrev Hom (E : IntermediateField F k) := E →ₐ[F] k

def rep (E : IntermediateField F k) [Normal F k] (a : Hom E) : k ≃ₐ[F] k :=
  AlgEquiv.ofBijective (a.liftNormal k) (Algebra.IsAlgebraic.algHom_bijective _)

lemma rep_val (E : IntermediateField F k) [Normal F k] (a : Hom E) (t : E) :
    rep E a t = a t := a.liftNormal_commutes k t

def relab (E : IntermediateField F k) (g : k ≃ₐ[F] k) : Equiv.Perm (Hom E) where
  toFun a := g.toAlgHom.comp a
  invFun a := g.symm.toAlgHom.comp a
  left_inv a := by ext z; simp
  right_inv a := by ext z; simp

lemma trivialize (h : Frame σ G w) [Normal F k] (x : M k n) :
    ∃ E : IntermediateField F k, FiniteDimensional F E ∧
      ∀ g : k ≃ₐ[F] k, ∀ a : Hom E,
        ga σ g (ga σ (rep E a) x) = ga σ (rep E (relab E g a)) x := by
  have nh : ∀ᶠ g : k ≃ₐ[F] k in nhds 1, ga σ g x = x := by
    have he (i j : Fin n) : ∀ᶠ g : k ≃ₐ[F] k in nhds 1, g (x i j) = x i j :=
      (stabilizer_isOpen_of_isIntegral (K := F) (x i j)).mem_nhds (Subgroup.one_mem _)
    filter_upwards [h.op.mem_nhds (Subgroup.one_mem _),
      eventually_all.mpr fun i => eventually_all.mpr (he i)] with g hg h'
    have heq : σ g = 1 := hg
    ext i j; simpa [ga_apply,heq] using h' i j
  obtain ⟨E,fd,fix⟩ := (krullTopology_mem_nhds_one_iff F k _).mp nh
  refine ⟨E,fd,fun g a => ?_⟩
  let b := rep E (relab E g a)
  have he : b⁻¹ * (g * rep E a) ∈ E.fixingSubgroup := by
    apply (E.mem_fixingSubgroup_iff _).mpr
    intro z hz
    have eq : b z = g (rep E a z) := by
      change rep E (relab E g a) (⟨z,hz⟩ : E).val = g (rep E a (⟨z,hz⟩ : E).val)
      rw [rep_val,rep_val]; rfl
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,← eq]
    exact b.symm_apply_apply _
  have he' : ga σ (b⁻¹ * (g * rep E a)) x = x := fix he
  have aux := congrArg (ga σ b) he'
  rw [← ga_mul,mul_inv_cancel_left] at aux
  rw [← ga_mul]; exact aux

lemma trace_ne (E : IntermediateField F k) [Fintype (Hom E)] :
    ∃ z : E, (∑ a : Hom E, a z) ≠ 0 := by
  by_contra! h
  have e : (∑ a : Hom E, (1:k) • a.toLinearMap) = 0 := by
    ext z
    simpa only [one_smul,LinearMap.sum_apply,AlgHom.toLinearMap_apply,LinearMap.zero_apply] using h z
  exact one_ne_zero (Fintype.linearIndependent_iff.mp
    (linearIndependent_algHom_toLinearMap F E k) (fun _ => 1) e E.val)
section Scales
variable {m : ℤ} {x y : M k n}

def Leading [IsAlgClosed k] (G : Set (M k n)) (w : Fin n → ℤ) (m : ℤ)
    (hm : 0 < m) (s : GroupData G) (st : ∀ a : kˣ, ∀ x ∈ G, ad (pt w a) x ∈ G) :
    Submodule k (M k n) where
  toAddSubmonoid := ⟨⟨{y | ∃ x ∈ G, deep w m x ∧ layer w m x = y}, by
    rintro _ _ ⟨x,hx,dx,rfl⟩ ⟨y,hy,dy,rfl⟩
    exact ⟨x*y,(s.group _ hx).2.2 _ hy, dx.prod dy hm⟩⟩, ⟨1,s.one,deep_one,layer_one hm⟩⟩
  smul_mem' := by
    rintro t _ ⟨x,hx,dx,rfl⟩
    by_cases ht : t = 0
    · rw [ht,zero_smul]; exact ⟨1,s.one,deep_one,layer_one hm⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq t (by omega : 0 < m.toNat)
    have hn : a ≠ 0 := by
      intro he; rw [he,zero_pow (by omega : 0 < m.toNat).ne'] at ha; exact ht ha.symm
    let u := Units.mk0 a hn
    have e : ((u^m : kˣ) : k) = t := by
      rw [← Int.toNat_of_nonneg hm.le, zpow_natCast,Units.val_pow_eq_pow_val]; exact ha
    refine ⟨_,st u _ hx,(dx.scale u).1,?_⟩
    rw [(dx.scale u).2,e]

def Frame.lspace [IsAlgClosed k] (h : Frame σ G w) (hm : 0 < m) : Submodule k (M k n) :=
  Leading G w m hm h.grp (fun a _ hx => (h.grp.group _ ((h.grp.group _ (h.co a)).2.2 _ hx)).2.2 _
    (h.grp.group _ (h.co a)).2.1)

lemma ga_inv (g : k ≃ₐ[F] k) (hx : IsUnit x) : ga σ g (x⁻¹) = (ga σ g x)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,Matrix.mul_nonsing_inv x ((Matrix.isUnit_iff_isUnit_det x).mp hx),map_one]

def defect (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (x : M k n) (g : k ≃ₐ[F] k) :=
  ga σ g x * x⁻¹

lemma defect_chain (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (hx : IsUnit x)
    (g l : k ≃ₐ[F] k) :
    ga σ g (defect σ x l) * defect σ x g = defect σ x (g*l) := by
  unfold defect
  rw [map_mul,ga_inv g hx,ga_mul,← mul_assoc,Matrix.nonsing_inv_mul_cancel_right]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (hx.map (ga σ g))

lemma Frame.correct [Normal F k] [IsAlgClosed k] (h : Frame σ G w)
    (hm : 0 < m) (hx : x ∈ G) (dx : ∀ g, deep w m (defect σ x g)) :
    ∃ y ∈ G, deep w m y ∧ ∀ g, deep w (m+1) (defect σ (y*x) g) := by
  classical
  obtain ⟨E,fd,fix⟩ := trivialize h x
  letI : Fintype (Hom E) := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := trace_ne E
  let t := ∑ a : Hom E, a z
  let c (a : Hom E) := a z / t
  have sc : ∑ a, c a = 1 := by unfold c; rw [← Finset.sum_div]; exact div_self hz
  have mapc (g : k ≃ₐ[F] k) (a : Hom E) : g (c a) = c (relab E g a) := by
    have gt : g t = t := by
      unfold t; rw [map_sum]
      exact Fintype.sum_equiv (relab E g) _ _ fun _ => rfl
    unfold c; rw [map_div₀,gt]; rfl
  let L (a : Hom E) := layer w m (defect σ x (rep E a))
  let D := ∑ a, c a • L a
  have ih := (h.grp.group _ hx)
  have hd : D ∈ h.lspace hm := by
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    exact ⟨_,(h.grp.group _ (h.stable _ _ hx)).2.2 _ ih.2.1, dx (rep E a),rfl⟩
  obtain ⟨y,hy,dy,ey⟩ := hd
  refine ⟨y,hy,dy,fun g => ?_⟩
  have ee : ga σ g D + layer w m (defect σ x g) = D := by
    change ga σ g (∑ a, c a • L a) + _ = ∑ a, c a • L a
    rw [map_sum]
    have sc' : ∑ a, g (c a) = 1 := by rw [← map_sum,sc,map_one]
    conv_lhs =>
      rhs; rw [← one_smul k (layer _ _ _),← sc',Finset.sum_smul]
    rw [← Finset.sum_add_distrib]
    apply Fintype.sum_equiv (relab E g)
    intro a
    rw [ga_smul,← smul_add,mapc]
    unfold L
    rw [ga_layer h.deg,← ((ga_deep h.deg g (dx (rep E a))).prod (dx g) hm).2,
       defect_chain σ ih.1]
    unfold defect; rw [ga_mul,fix]
  have ey' : defect σ (y*x) g = ga σ g y * defect σ x g * y⁻¹ := by
    unfold defect
    rw [map_mul,Matrix.mul_inv_rev]
    simp only [mul_assoc]
  rw [ey']
  have gy := ga_deep h.deg g dy
  obtain ⟨d₁,h₁⟩ := gy.prod (dx g) hm
  obtain ⟨d₂,h₂⟩ := d₁.prod (dy.inv hm) hm
  apply d₂.zero hm
  rw [h₂,h₁,dy.lyInv hm,← ga_layer h.deg,ey,ee,add_neg_cancel]

lemma depth_bound (w : Fin n → ℤ) : ∃ N : ℤ, ∀ i j, w i - w j < N := by
  obtain ⟨u,hu⟩ := (Set.finite_range fun z : Fin n × Fin n => w z.1 - w z.2).bddAbove
  exact ⟨u+1,fun i j => by have hh : w i - w j ≤ u := hu (Set.mem_range_self (i,j)); omega⟩

lemma Frame.lift [Normal F k] [IsAlgClosed k] (h : Frame σ G w)
    (hm : 0 < m) (hx : x ∈ G) (dx : deep w m x)
    (inv : ∀ g, ga σ g (layer w m x) = layer w m x) :
    ∃ y ∈ G, deep w m y ∧ layer w m y = layer w m x ∧ ∀ g, ga σ g y = y := by
  have base (g) : deep w (m+1) (defect σ x g) := by
    have hg := ga_deep h.deg g dx
    obtain ⟨hd,he⟩ := hg.prod (dx.inv hm) hm
    apply hd.zero hm
    rw [he,dx.lyInv hm,← ga_layer h.deg, inv, add_neg_cancel]
  have allN (l : ℕ) :
      ∃ y ∈ G, deep w m y ∧ layer w m y = layer w m x ∧
        ∀ g, deep w (m+1+l) (defect σ y g) := by
    induction l with
    | zero => exact ⟨x,hx,dx,rfl,by simpa using base⟩
    | succ l ih =>
      obtain ⟨y,hy,dy,ey,fy⟩ := ih
      obtain ⟨z,hz,dz,ez⟩ := h.correct (by omega : 0 < m+1+(l:ℤ)) hy fy
      have d' : deep w m z := fun i j h => dz i j (by omega)
      have zz : layer w m z = 0 := by
        ext i j
        by_cases he : w i - w j = m
        · have hn : i ≠ j := by intro hj; subst j; omega
          simp [layer,he,dz.entry (by omega : w i - w j < m+1+(l:ℤ)),one_apply_ne hn]
        · simp [layer,he]
      refine ⟨_,(h.grp.group _ hz).2.2 _ hy,(d'.prod dy hm).1,?_,?_⟩
      · rw [(d'.prod dy hm).2,zz,zero_add,ey]
      · simpa only [Nat.cast_succ,← add_assoc] using ez
  obtain ⟨N,hN⟩ := depth_bound w
  obtain ⟨y,hy,dy,ey,fy⟩ := allN N.toNat
  refine ⟨y,hy,dy,ey,fun g => ?_⟩
  have e : ga σ g y * y⁻¹ = 1 := by
    ext i j
    have := hN i j
    exact (fy g).entry (by omega)
  simpa only [Matrix.nonsing_inv_mul_cancel_right _ _ (h.grp.det hy),one_mul]
    using congrArg (fun a => a*y) e

lemma Frame.spanning [Normal F k] [IsAlgClosed k] (h : Frame σ G w)
    (hm : 0 < m) (hx : x ∈ G) (dx : deep w m x)
    (f : M k n →ₗ[k] k)
    (hf : ∀ y ∈ G, deep w m y → (∀ g, ga σ g y = y) → f (layer w m y) = 0) :
    f (layer w m x) = 0 := by
  classical
  obtain ⟨E,fd,fix⟩ := trivialize h x
  letI : Fintype (Hom E) := Fintype.ofFinite _
  let L (a : Hom E) := layer w m (ga σ (rep E a) x)
  have hs (z : E) : (∑ a : Hom E, f (L a) * a z) = 0 := by
    let D := ∑ a : Hom E, a z • L a
    have e : D ∈ h.lspace hm := by
      apply Submodule.sum_mem
      intro a _
      apply Submodule.smul_mem
      exact ⟨_,h.stable _ _ hx,ga_deep h.deg (rep E a) dx,rfl⟩
    have gD (g) : ga σ g D = D := by
      unfold D
      rw [map_sum]
      apply Fintype.sum_equiv (relab E g)
      intro a
      unfold L
      rw [ga_smul, ga_layer h.deg,fix]; rfl
    obtain ⟨t,ht,dt,et⟩ := e
    obtain ⟨y,hy,dy,ey,ay⟩ := h.lift hm ht dt (by rw [et]; exact gD)
    have hy' := hf y hy dy ay
    rw [ey,et] at hy'
    simpa only [D,map_sum,map_smul,smul_eq_mul,mul_comm] using hy'
  have zt : (∑ a : Hom E, f (L a) • a.toLinearMap) = 0 := by
    ext z
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,AlgHom.toLinearMap_apply,
      LinearMap.zero_apply] using hs z
  have tt := Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap F E k)
    (fun a => f (L a)) zt E.val
  have fixed : ga σ (rep E E.val) x = x := by
    have eq : relab E (rep E E.val) E.val = E.val := by
      ext z
      exact rep_val E E.val z
    have he := fix (rep E E.val) E.val
    rw [eq] at he
    exact (ga σ (rep E E.val)).injective he
  simpa only [L,fixed] using tt
end Scales

section Powers
variable (p : ℕ) [Fact p.Prime] [CharP k p]

lemma frob_step {ι : Type} (T : Finset ι) (a c : ι → k)
    (hz : ∀ᶠ l : ℕ in atTop, ∑ i ∈ T, c i * (a i)^(p^l) = 0) :
    (∑ i ∈ T, c i * a i) = 0 := by
  classical
  induction T using Finset.strongInductionOn generalizing a c
  · rename_i T ih
    by_cases h : ∀ i ∈ T, c i = 0
    · exact Finset.sum_eq_zero fun i hi => by rw [h i hi,zero_mul]
    push Not at h
    obtain ⟨j,hj,hc⟩ := h
    let d i := c j * c i ^ p - c j ^ p * c i
    let A l := ∑ i ∈ T, c i * (a i)^(p^l)
    have id (l : ℕ) :
        (∑ i ∈ T.erase j, d i * (a i)^(p^(l+1))) =
        c j * (A l)^p - c j ^ p * A (l+1) := by
      have hjd : d j = 0 := by unfold d; ring
      have e := Finset.sum_erase_add T (fun i => d i * (a i)^(p^(l+1))) hj
      rw [hjd, zero_mul,add_zero] at e
      rw [e]
      unfold A
      rw [← frobenius_def (R:=k) p,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, frobenius_def, frobenius_def,pow_succ,pow_mul]
      unfold d; ring
    have id0 (l : ℕ) : c j * (A l)^p - c j ^ p * A (l+1) = 0 := by
      rw [← id]
      refine ih _ (Finset.erase_ssubset hj) (fun i => a i ^ (p^(l+1))) d ?_
      obtain ⟨N,hN⟩ := eventually_atTop.1 hz
      filter_upwards [eventually_ge_atTop N] with b hb
      simp only [← pow_mul,← pow_add,add_right_comm l 1 b]
      rw [id]
      have h1 : A (l+b) = 0 := hN _ (by omega)
      have h2 : A (l+b+1) = 0 := hN _ (by omega)
      rw [h1,h2,zero_pow (Fact.out : p.Prime).ne_zero,mul_zero,mul_zero,sub_zero]
    obtain ⟨l,hl⟩ := hz.exists
    have back (s : ℕ) (h0 : A s = 0) : A 0 = 0 := by
      induction s with
      | zero => exact h0
      | succ s ih =>
        apply ih
        have eq := id0 s
        rw [h0,mul_zero,sub_zero] at eq
        exact (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp ((mul_eq_zero.mp eq).resolve_left hc)
    simpa only [A,pow_zero,pow_one] using back l hl

abbrev fr (l : ℕ) : M k n →+* M k n := (iterateFrobenius k p l).mapMatrix

lemma frob_linear (x : M k n) (f : M k n →ₗ[k] k)
    (hz : ∀ᶠ l : ℕ in atTop, f (fr p l x) = 0) : f x = 0 := by
  let c (s : Fin n × Fin n) := f (Matrix.single s.1 s.2 1)
  have e (y : M k n) : f y = ∑ i : Fin n × Fin n, c i * y i.1 i.2 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single y]
    rw [map_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have es : Matrix.single i j (y i j) = (y i j) • Matrix.single i j (1:k) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [es,map_smul,smul_eq_mul,mul_comm]
  rw [e]
  apply frob_step (k := k) p Finset.univ (fun s : Fin n × Fin n => x s.1 s.2) c
  filter_upwards [hz] with l hl
  rw [e] at hl
  exact hl

def sep (F : Type) [Field F] [Algebra F k] (x : M k n) :=
  ∀ i j, x i j ∈ separableClosure F k

lemma eventually_sep (F : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] (x : M k n) :
    ∀ᶠ l in atTop, sep F (fr p l x) := by
  haveI : CharP (separableClosure F k) p :=
    (algebraMap (separableClosure F k) k).charP (algebraMap (separableClosure F k) k).injective p
  unfold sep
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  obtain ⟨s,a,ha⟩ := IsPurelyInseparable.pow_mem (separableClosure F k) p (x i j)
  filter_upwards [eventually_ge_atTop s] with l hl
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hx : (x i j)^(p^s) ∈ separableClosure F k := ha ▸ a.property
  change iterateFrobenius k p (s+z) (x i j) ∈ _
  rw [iterateFrobenius_def,pow_add,pow_mul]
  exact pow_mem hx _

def rationalPt (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (x : M k n) :=
  sep F x ∧ ∀ g, ga σ g x = x

lemma Frame.rational_span [Normal F k] [IsAlgClosed k] (h : Frame σ G w) {m : ℤ}
    (frob : ∀ l, ∀ x ∈ G, fr p l x ∈ G)
    (hm : 0 < m) {x : M k n} (hx : x ∈ G) (dx : deep w m x)
    (L : Submodule k (M k n))
    (hL : ∀ y ∈ G, deep w m y → rationalPt σ y → layer w m y ∈ L) : layer w m x ∈ L := by
  by_contra hn
  obtain ⟨f,ne,le⟩ := Submodule.exists_le_ker_of_notMem hn
  apply ne
  apply h.spanning hm hx dx f
  intro y hy dy gy
  apply frob_linear p
  filter_upwards [eventually_sep p F y] with l hl
  have ef (z : M k n) (i j) : fr p l z i j = (z i j)^(p^l) := by
    exact iterateFrobenius_def p l _
  have ed : deep w m (fr p l y) := by
    intro i j hij
    rw [← (fr p l).map_one,← map_sub,ef,dy i j hij,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have eg (g) : ga σ g (fr p l y) = fr p l y := by
    ext i j
    rw [ga_apply,ef, map_pow,← ga_apply,gy,ef]
  have eq : fr p l (layer w m y) = layer w m (fr p l y) := by
    ext i j
    rw [ef]
    simp only [layer,of_apply,ef]
    split <;> simp [(Fact.out : p.Prime).ne_zero]
  rw [eq]
  exact le (hL _ (frob l _ hy) ed ⟨hl,eg⟩)
end Powers

section Density
variable {x y : M k n}
lemma sep.one (F : Type) [Field F] [Algebra F k] : sep F (1 : M k n) := by
  intro i j; rw [Matrix.one_apply]; split <;> simp

lemma sep.mul (hx : sep F x) (hy : sep F y) : sep F (x*y) := by
  intro i j; rw [Matrix.mul_apply]
  exact sum_mem (fun a _ => mul_mem (hx i a) (hy a j))

lemma sep.inv (hx : sep F x) (hu : IsUnit x) : sep F x⁻¹ := by
  let t : M (separableClosure F k) n := Matrix.of fun i j => ⟨_,hx i j⟩
  let r := algebraMap (separableClosure F k) k
  have e : r.mapMatrix t = x := rfl
  have ht : IsUnit t.det := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have hd := r.map_det t
    rw [e,he,map_zero] at hd
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hd.symm
  have hi : x⁻¹ = r.mapMatrix t⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← e,← map_mul,Matrix.mul_nonsing_inv t ht,map_one]
  rw [hi]
  exact fun i j => (t⁻¹ i j).property

lemma rationalPt.one (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) : rationalPt σ 1 :=
  ⟨sep.one F,fun _ => map_one _⟩
lemma rationalPt.mul (hx : rationalPt σ x) (hy : rationalPt σ y) : rationalPt σ (x*y) :=
  ⟨hx.1.mul hy.1,fun g => by rw [map_mul,hx.2,hy.2]⟩
lemma rationalPt.inv (hx : rationalPt σ x) (hu : IsUnit x) : rationalPt σ x⁻¹ :=
  ⟨hx.1.inv hu,fun g => by rw [ga_inv g hu,hx.2]⟩

def baseUnit (k : Type) [Field k] [Algebra F k] (a : Fˣ) : kˣ :=
  Units.map (algebraMap F k).toMonoidHom a

lemma Frame.diag (h : Frame σ G w) (a : Fˣ) :
    rationalPt σ (pt w (baseUnit k a)) := by
  constructor
  · intro i j
    by_cases hn : i = j
    · subst j
      rw [pt,Matrix.diagonal_apply_eq,baseUnit, ← map_zpow]
      exact (separableClosure F k).algebraMap_mem _
    · rw [pt,Matrix.diagonal_apply_ne _ hn]; exact zero_mem _
  intro g
  ext i j
  by_cases he : i = j
  · subst j
    rw [ga_apply,pt,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,h.deg]
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀]
    change (g (algebraMap F k (a:F))) ^ _ = _
    rw [AlgEquiv.commutes]; rfl
  · rw [ga_apply,pt,Matrix.diagonal_apply_ne _ ((σ g⁻¹).injective.ne he),
      Matrix.diagonal_apply_ne _ he,map_zero]

def fixedU (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (G : Set (M k n)) (w : Fin n → ℤ) :=
  {x ∈ G | deep w 1 x ∧ rationalPt σ x}

def hull (S : Set (M k n)) :=
  {x : M k n | IsUnit x ∧ ∀ f : P k n, WG.zero S f → ev x f = 0}

lemma inside {S : Set (M k n)} (h : GroupData S) : S ⊆ hull S :=
  fun x hx => ⟨(h.group x hx).1,fun _ hz => hz x hx⟩

lemma mapHull {S : Set (M k n)} (h : GroupData S) (hx : x ∈ hull S)
    {f : M k n → k} (hf : rational f) (hf0 : ∀ z ∈ S, f z = 0) : f x = 0 := by
  obtain ⟨d,p,hp⟩ := hf
  have hn : IsUnit x.det := (Matrix.isUnit_iff_isUnit_det _).mp hx.1
  have hh := hx.2 p fun z hz => by rw [← ev_self,hp _ (h.det hz),hf0 z hz,mul_zero]
  rw [hp _ hn] at hh
  exact (mul_eq_zero.mp hh).resolve_left ((hn.pow _).ne_zero)

lemma hullGroup {S : Set (M k n)} (h : GroupData S) : GroupData (hull S) where
  one := inside h h.one
  group := by
    intro z hz
    refine ⟨hz.1,⟨Matrix.isUnit_nonsing_inv_iff.mpr hz.1,fun f hf => ?_⟩,?_⟩
    · exact mapHull h hz (ratMat.inv.ev f) (fun y hy => hf _ (h.group y hy).2.1)
    intro y hy
    refine ⟨hz.1.mul hy.1,fun f hf => ?_⟩
    apply mapHull h hz ((ratMat.id.mul (ratMat.const y)).ev f)
    intro u hu
    exact mapHull h hy (((ratMat.const u).mul ratMat.id).ev f)
      fun v hv => hf _ (prodG h hu hv)

lemma Frame.fixedU (h : Frame σ G w) : GroupData (RParIntegral100.fixedU σ G w) where
  one := ⟨h.grp.one,deep_one,rationalPt.one _⟩
  group := by
    rintro z ⟨hz,hd,hr⟩
    obtain ⟨hu,hi,ht⟩ := h.grp.group z hz
    refine ⟨hu,⟨hi,hd.inv (by decide),hr.inv hu⟩,?_⟩
    rintro v ⟨hv,dv,rv⟩
    exact ⟨ht v hv,(hd.prod dv (by decide)).1,hr.mul rv⟩

lemma interpolate {F : Type} [Field F] [Algebra F k] [Infinite F] {f : P k n}
    (dx : deep w 1 x)
    (h : ∀ a : Fˣ, ev (ad (pt w (baseUnit k a)) x) f = 0) (t : kˣ) :
    ev (ad (pt w t) x) f = 0 := by
  let z := (-w)
  let q := MvPolynomial.eval₂ Polynomial.C (coords (WN.curve z x)) f
  have he (a : k) : q.eval a = ev (WN.scaled z x a) f := by
    change Polynomial.evalRingHom a (MvPolynomial.eval₂ _ _ _) = _
    rw [MvPolynomial.eval₂_comp_left, ← WN.curve_eval]
    have heq : (Polynomial.evalRingHom a).comp Polynomial.C = algebraMap k k := by
      ext; simp
    rw [heq]; rfl
  have hs (a : kˣ) : WN.scaled z x a.val = ad (pt w a) x := by
    ext i j
    rw [ad, WY.Cycle.tor_conj_entry,WN.scaled,Matrix.of_apply]
    change x i j * (a:k) ^ ((-w j)-(-w i)).toNat = _
    rw [neg_sub_neg, mul_comm]
    by_cases hd : w i - w j < 0
    · have hn : i ≠ j := fun e => (ne_of_lt (sub_neg.mp hd)) (congrArg w e)
      rw [dx.entry (by omega : w i - w j < 1),one_apply_ne hn,mul_zero,mul_zero]
    rw [← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg (not_lt.mp hd)]
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi := Set.infinite_univ.sdiff (Set.finite_singleton (0:F))
    refine (hi.image (algebraMap F k).injective.injOn).mono ?_
    rintro _ ⟨a,ha,rfl⟩
    let b := Units.mk0 a (show a ≠ 0 from ha.2)
    change q.eval (baseUnit k b).val = 0
    rw [he,hs]; exact h b
  rw [← hs,← he,hq,Polynomial.eval_zero]

lemma Frame.scale [Infinite F] (h : Frame σ G w) (a : kˣ)
    (x : M k n) (hx : x ∈ hull (RParIntegral100.fixedU σ G w)) :
    ad (pt w a) x ∈ hull (RParIntegral100.fixedU σ G w) := by
  have u := (h.grp.group _ (h.co a)).1
  refine ⟨(u.mul hx.1).mul (Matrix.isUnit_nonsing_inv_iff.mpr u),fun f hf => ?_⟩
  apply mapHull h.fixedU hx ((((ratMat.const _).mul ratMat.id).mul (ratMat.const _)).ev f)
  rintro y ⟨hy,dy,ry⟩
  apply interpolate (F := F) dy _ a
  intro t
  have z := h.co (baseUnit k t)
  have rz := h.diag t
  exact hf _ ⟨prodG h.grp (prodG h.grp z hy) (h.grp.group _ z).2.1,(dy.scale _).1,
    (rz.mul ry).mul (rz.inv (h.grp.group _ z).1)⟩

lemma Frame.dense [Infinite F] [Normal F k] [IsAlgClosed k] (h : Frame σ G w)
    (p : ℕ) [Fact p.Prime] [CharP k p] (frob : ∀ l, ∀ x ∈ G, fr p l x ∈ G)
    (hx : x ∈ G) (dx : deep w 1 x) : x ∈ hull (RParIntegral100.fixedU σ G w) := by
  let S := hull (RParIntegral100.fixedU σ G w) ∩ G
  have st : GroupData S := by
    have q := hullGroup h.fixedU
    refine ⟨⟨q.one,h.grp.one⟩,?_⟩
    rintro v ⟨hv,hv'⟩
    obtain ⟨u,i,t⟩ := q.group v hv
    obtain ⟨_,i',t'⟩ := h.grp.group v hv'
    exact ⟨u,⟨i,i'⟩,fun b hb => ⟨t b hb.1,t' b hb.2⟩⟩
  have sc (a : kˣ) (x) (hx : x ∈ S) : ad (pt w a) x ∈ S :=
    ⟨h.scale a _ hx.1, prodG h.grp (prodG h.grp (h.co a) hx.2) (h.grp.group _ (h.co a)).2.1⟩
  obtain ⟨N,hN⟩ := depth_bound w
  have upper (l : ℕ) {m : ℤ} (hm : 0 < m) (e : N ≤ m+l)
      {y : M k n} (hy : y ∈ G) (dy : deep w m y) : y ∈ S := by
    induction l generalizing m y with
    | zero =>
      have ey : y = 1 := by ext i j; exact dy.entry ((hN i j).trans_le (by omega))
      rw [ey]; exact st.one
    | succ l ih =>
      have v : layer w m y ∈ Leading S w m hm st sc := by
        apply h.rational_span p frob hm hy dy
        intro u hu du ru
        have d : deep w 1 u := fun i j he => du i j (by omega)
        exact ⟨u,⟨inside h.fixedU ⟨hu,d,ru⟩,hu⟩,du,rfl⟩
      obtain ⟨u,hu,du,eu⟩ := v
      obtain ⟨dd,ee⟩ := (du.inv hm).prod dy hm
      have hi := ih (by omega : 0 < m+1) (by omega)
        (prodG h.grp (h.grp.group _ hu.2).2.1 hy)
        (dd.zero hm (by rw [ee,du.lyInv hm,eu,neg_add_cancel]))
      have ok := prodG st hu hi
      rwa [Matrix.mul_nonsing_inv_cancel_left _ _ (h.grp.det hu.2)] at ok
  exact (upper N.toNat (by decide : (0:ℤ)<1) (by omega) hx dx).1
end Density
end Descent

section Lin
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC LiuWeyl.WN

variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}
  {w : Fin n → ℤ}

def blocks (G : Set (M k n)) (w : Fin n → ℤ) := {g ∈ G | block w g}

lemma blk_high {a : M k n} (h : block w a) : High w 0 a :=
  fun i j hij => h i j (by omega)

lemma blk_inv {a : M k n} (h : block w a) (hu : IsUnit a) : block w a⁻¹ := by
  have h' : block (-w) a := fun i j hij => h i j (by simpa using hij)
  intro i j hij
  rcases hij.lt_or_gt with hi|hi
  · exact (blk_high h).inv hu i j (by omega)
  · exact (blk_high h').inv hu i j (by simp only [Pi.neg_apply]; omega)

lemma blk_mul {a b : M k n} (ha : block w a) (hb : block w b) : block w (a*b) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : w i = w l
  · rw [hb _ _ (h ▸ hij),mul_zero]
  · rw [ha _ _ h, zero_mul]

lemma blk_data (h : GroupData G) : GroupData (blocks G w) where
  one := ⟨h.one,fun i j hij => Matrix.one_apply_ne (fun e => hij (congrArg w e))⟩
  group := by
    rintro x ⟨hx,hb⟩
    obtain ⟨hu,hi,hm⟩ := h.group x hx
    exact ⟨hu,⟨hi,blk_inv hb hu⟩,fun y hy => ⟨hm y hy.1, blk_mul hb hy.2⟩⟩

lemma blk_pt (hw : co G w) (a : kˣ) : pt w a ∈ blocks G w :=
  ⟨hw a,fun _ _ hij => pt_diag _ _ _ _ (fun e => hij (congrArg w e))⟩

lemma blk_closed (hc : closed G) : closed (blocks G w) := by
  intro x hx hp
  refine ⟨hc x hx (fun p h => hp p fun y hy => h y hy.1),?_⟩
  intro i j hij
  have he := hp (MvPolynomial.X (i,j)) (fun y hy => by
    rw [MvPolynomial.eval_X]
    exact hy.2 i j hij)
  rw [ev_self, MvPolynomial.eval_X] at he
  exact he

def fracOn (S : Set (M k n)) (f : M k n → k) :=
  ∃ q r : WG.P k n, ∀ x ∈ S, ev x r ≠ 0 ∧ ev x q = f x * ev x r

variable {S : Set (M k n)} {f g : M k n → k}

lemma fc (a : k) : fracOn S (fun _ => a) :=
  ⟨MvPolynomial.C a,1,fun _ _ => by simp [ev]⟩
lemma fx (i j : Fin n) : fracOn S (fun x => x i j) :=
  ⟨MvPolynomial.X (i,j),1,fun _ _ => by simp [ev,coords]⟩
lemma fadd (hf : fracOn S f) (hg : fracOn S g) : fracOn S (fun x => f x + g x) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a*d+c*b,b*d,fun x hx => ?_⟩
  simp only [map_add,map_mul,(ha x hx).2,(hc x hx).2]
  exact ⟨mul_ne_zero (ha x hx).1 (hc x hx).1,by ring⟩
lemma fmul (hf : fracOn S f) (hg : fracOn S g) : fracOn S (fun x => f x * g x) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a*c,b*d,fun x hx => ?_⟩
  simp only [map_mul,(ha x hx).2,(hc x hx).2]
  exact ⟨mul_ne_zero (ha x hx).1 (hc x hx).1,by ring⟩
lemma feval {α : Type} {p : M k n → α → k} (hp : ∀ i, fracOn S (fun x => p x i))
    (q : MvPolynomial α k) : fracOn S (fun x => MvPolynomial.eval (p x) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (fc (S:=S) a)
  | add p q a b => simp only [map_add]; exact fadd a b
  | mul_X p i a => simp only [map_mul,MvPolynomial.eval_X]; exact fmul a (hp i)
lemma frac_image (hi : irred S) {F : M k n → M k n} 
    (hf : ∀ i j, fracOn S (fun x => F x i j)) : irred (F '' S) := by
  intro p q h
  have rat (a : WG.P k n) := feval (p:=fun x => coords (F x))
    (fun i => hf i.1 i.2) a
  obtain ⟨a,b,ha⟩ := rat p
  obtain ⟨c,d,hc⟩ := rat q
  have hz : zero S (a*c) := by
    intro x hx
    have he := h _ (Set.mem_image_of_mem _ hx)
    rw [map_mul] at he
    rw [← ev_self, map_mul, (ha x hx).2, (hc x hx).2, mul_mul_mul_comm, he, zero_mul]
  rcases hi a c hz with e|e
  · left
    rintro _ ⟨x,hx,rfl⟩
    exact (mul_eq_zero.mp ((ha x hx).2.symm.trans
      ((ev_self _ _).trans (e x hx)))).resolve_right (ha x hx).1
  · right
    rintro _ ⟨x,hx,rfl⟩
    exact (mul_eq_zero.mp ((hc x hx).2.symm.trans
      ((ev_self _ _).trans (e x hx)))).resolve_right (hc x hx).1

abbrev cell (G : Set (M k n)) (w : Fin n → ℤ) := {x ∈ G | OpenCell w x}

lemma irr_nonzero {q : WG.P k n} (hi : irred G) (hn : ¬zero G q) :
    irred {x ∈ G | ev x q ≠ 0} := by
  intro a b h
  exact (hi a b (irr_cut hi hn h)).imp
    (fun h x hx => h x hx.1) (fun h x hx => h x hx.1)

lemma irr_cell (h : GroupData G) (hi : irred G) : irred (cell G w) := by
  have he : cell G w = {x ∈ G | ev x (cellPoly w (1 : M k n)) ≠ 0} := by
    ext x
    simp only [cell,Set.mem_setOf_eq,ev_self,cell_open,one_mul]
  rw [he]
  exact irr_nonzero hi (fun hz => (cell_open w (1 : M k n) 1).mpr
    (by simpa using open_cell_one (E:=k) w) (hz _ h.one))

lemma fracReduce (i j : Fin n) : fracOn (cell G w) (fun x => reduce w x i j) := by
  by_cases e : w j ≤ w i
  · let I := principal w i (genericMatrix k n)
    let a : Cut w i := ⟨i,le_rfl⟩
    let b : Cut w i := ⟨j,e⟩
    refine ⟨I.adjugate a b,I.det,?_⟩
    intro x hx
    have hm : (ev x).mapMatrix I = principal w i x := by
      change principal w i ((ev x).mapMatrix (genericMatrix k n)) = _
      rw [generic_eval]
    rw [AlgHom.map_det, hm]
    have hn := (hx.2 i).ne_zero
    refine ⟨hn,?_⟩
    change (ev x).mapMatrix I.adjugate a b = reduce w x i j * (principal w i x).det
    rw [AlgHom.map_adjugate,hm]
    simp only [WN.reduce,Matrix.of_apply,dif_pos e,
      Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
    rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]
  · simp only [reduce,Matrix.of_apply,dif_neg e]
    exact fc 0

def diagonalPart (w : Fin n → ℤ) (x : M k n) := WC.ray w (reduce w x) 0
lemma dpart_poly (i j : Fin n) :
    fracOn (cell G w) (fun x => diagonalPart w x i j) :=
  fmul (fracReduce i j) (fc _)

lemma blk_ray {x : M k n} (hh : High w 0 x) : block w (WC.ray w x 0) := by
  intro i j hij
  rw [WC.ray,Matrix.of_apply]
  rcases hij.lt_or_gt with e|e
  · rw [hh i j (by omega),zero_mul]
  · rw [zero_pow (by omega : (w i-w j).toNat ≠ 0),mul_zero]

lemma ray_blk {x : M k n} (hh : block w x) : WC.ray w x 0 = x := by
  ext i j
  by_cases he : w i = w j
  · simp [WC.ray, he]
  exact ((blk_ray (blk_high hh)) _ _ he).trans (hh _ _ he).symm

lemma reduceHigh {x : M k n} (hh : High w 0 x) (hu : IsUnit x) : reduce w x = x⁻¹ := by
  have hq := reduce_high w x
  have hu' := reduce_lower (minor_ne.mp (hh.minor_unit hu))
  have hd : High w 0 (reduce w x * x) := hq.mul hh
  have he : reduce w x * x = 1 := by
    ext i j
    by_cases hij : w j ≤ w i
    · exact hu' _ _ hij
    rw [hd _ _ (by omega),Matrix.one_apply_ne (fun h : i = j => hij (congrArg w h).ge)]
  exact Matrix.inv_eq_left_inv he |>.symm

lemma reduceMem [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    {x : M k n} (hx : x ∈ G) (he : OpenCell w x) : reduce w x ∈ G := by
  have h1 := (h.group _ hx).1
  have h2 := reduce_lower he
  have h3 := triangular_point h hw _ _ _ (rational_point hx) h1 (reduce_high w x) h2 rfl
  have eq := factor_eq h1 (show reduce w x * x = _ from rfl)
  rw [eq]
  exact (h.group _ (hc _ h2.unit h3)).2.2 _ (h.group _ hx).2.1

lemma irr_block [Infinite k] (h : GroupData G) (hi : irred G)
    (hc : closed G) (hw : co G w) : irred (blocks G w) := by
  have he : diagonalPart w '' cell G w = blocks G w := by
    ext x
    constructor
    · rintro ⟨a,⟨ha,hp⟩,rfl⟩
      exact ⟨ray_limit h hc hw (reduceMem h hc hw ha hp) (reduce_high w a),
        blk_ray (reduce_high w a)⟩
    rintro ⟨ha,hb⟩
    obtain ⟨hu,hv,_⟩ := h.group _ ha
    have hu' := (h.group _ hv).1
    have hh := blk_high (blk_inv hb hu)
    refine ⟨x⁻¹,⟨hv,minor_ne.mp (hh.minor_unit hu')⟩,?_⟩
    rw [diagonalPart, reduceHigh hh hu',Matrix.nonsing_inv_nonsing_inv _ (h.det ha),ray_blk hb]
  rw [← he]
  exact frac_image (irr_cell h hi) dpart_poly

lemma closed_ad (hc : closed G) {q : M k n} (hu : IsUnit q.det) : closed (ad q '' G) := by
  intro y hy hp
  refine ⟨ad q⁻¹ y, hc _ ?_ ?_,ad_right hu _⟩
  · have hq := (Matrix.isUnit_iff_isUnit_det _).mpr hu
    exact ((Matrix.isUnit_nonsing_inv_iff.mpr hq).mul hy).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hq))
  intro f hf
  rw [← conj_eval]
  apply hp
  rintro _ ⟨x,hx,rfl⟩
  rw [← ev_self,conj_eval,ad_left hu,ev_self]
  exact hf x hx
def bracketMatrix {R : Type} [CommRing R] (w : Fin n → ℤ) (t : M R n) :
    Matrix (IX n) (IX n) R := Matrix.of fun a b =>
  (if a.1 = b.1 then t b.2 a.2 else 0) -
    (if b.2 = a.2 then if w b.1 = w b.2 then 0 else t a.1 b.1 else 0)

def bracketDet (k : Type) [Field k] (w : Fin n → ℤ) : P k n :=
  (bracketMatrix w (Matrix.of fun i j => MvPolynomial.X (i,j) : M (P k n) n)).det

lemma evalBD (t : M k n) : ev t (bracketDet k w) = (bracketMatrix w t).det := by
  rw [bracketDet, AlgHom.map_det]
  congr 1
  ext a b
  simp only [AlgHom.mapMatrix_apply,Matrix.map_apply,bracketMatrix,of_apply,
    ev, map_sub,apply_ite (MvPolynomial.aeval _), map_zero,MvPolynomial.aeval_X,coords]

lemma bracketMul (t y : M k n) :
    (bracketMatrix w t).mulVec (coords y) =
      coords (y*t - t*y + t*piece w 0 y) := by
  funext a
  rcases a with ⟨i,j⟩
  simp only [mulVec,dotProduct,coords,bracketMatrix,of_apply,sub_mul,Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  rw [Matrix.add_apply, Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,
    show ∀ a b c : k, a - b + c = a - (b-c) from fun a b c => by ring]
  conv_rhs => rhs; rw [← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro a _; exact mul_comm _ _
  apply Finset.sum_congr rfl
  intro j' _
  by_cases e : w j' = w j
  · simp [piece,e]
  · simp [piece,e,sub_eq_zero]

lemma bracketPt (a : kˣ) : bracketMatrix w (pt w a) = Matrix.diagonal
    (fun z : IX n => ((a ^ (w z.2) : kˣ):k) -
      (if w z.1 = w z.2 then 0 else ((a ^ (w z.1) : kˣ):k))) := by
  ext ⟨i,j⟩ ⟨l,u⟩
  by_cases e : i = l <;> by_cases e' : j = u <;>
    simp_all [bracketMatrix,pt, diagonal_apply, Ne.symm]

lemma regularBD [Infinite k] (hw : co G w) : ¬zero (blocks G w) (bracketDet k w) := by
  have hi : irred (Set.range (pt w : kˣ → M k n)) := irr_pt _
  let f := fun z : IX n => (MvPolynomial.X (z.2,z.2) -
    (if w z.1 = w z.2 then 0 else MvPolynomial.X (z.1,z.1)) : P k n)
  have hf (a : kˣ) (z) : ev (pt w a) (f z) = ((a ^ w z.2 : kˣ):k) -
      (if w z.1 = w z.2 then 0 else ((a ^ w z.1 : kˣ):k)) := by
    by_cases h : w z.1 = w z.2 <;> simp [f,h,ev,coords,pt]
  have hn : ∀ z ∈ Finset.univ, ¬zero (Set.range (pt w : kˣ → M k n)) (f z) := by
    intro z _ h
    have e (a : kˣ) := h _ (Set.mem_range_self a)
    simp_rw [← ev_self,hf] at e
    by_cases h : w z.1 = w z.2
    · simpa [h] using e 1
    exact h (zpow_eq_ext (k := k) fun a => (by simpa [h,sub_eq_zero,eq_comm] using e a))
  intro hz
  apply irr_prod hi Finset.univ f ⟨_,Set.mem_range_self 1⟩ hn
  rintro _ ⟨a,rfl⟩
  have e := hz _ (blk_pt hw a)
  rw [← ev_self, evalBD, bracketPt,Matrix.det_diagonal] at e
  rw [← ev_self,map_prod]
  simpa only [hf] using e

abbrev tangentSpace (G : Set (M k n)) (h : GroupData G) : Submodule k (M k n) where
  toAddSubmonoid := ⟨⟨{x | lie G x}, fun {_ _} hx hy => lie_plus hx hy⟩, lie_0 h⟩
  smul_mem' := fun a _ hx => lie_scale h hx a

lemma lieWeight [Infinite k] (h : GroupData G) (hw : co G w) {x : M k n}
    (hx : lie G x) (d : ℤ) : lie G (piece w d x) :=
  TangentAt.piece (a := RingHom.id k) h hw hx d

lemma derivIn [Infinite k] (h : GroupData G) (hw : co G w)
    {t x : M k n} (ht : t ∈ G) (hx : x ∈ tangentSpace G h) :
    adjDiff t x + piece w 0 x ∈ tangentSpace G h := by
  change lie G x at hx
  change lie G _
  exact lie_plus (adjDiff_lie h ht hx) (lieWeight h hw hx 0)

set_option maxHeartbeats 700000 in
def derivMap [Infinite k] (h : GroupData G) (hw : co G w)
    {t : M k n} (ht : t ∈ G) : tangentSpace G h →ₗ[k] tangentSpace G h where
  toFun x := ⟨adjDiff t x.val + piece w 0 x.val, derivIn h hw ht x.property⟩
  map_add' x y := by
    apply Subtype.ext
    have pe : piece w 0 (x.val+y.val) = piece w 0 x.val + piece w 0 y.val := by
      ext i j; simp [piece]; try split <;> simp
    simp only [Submodule.coe_add,adjDiff,Matrix.mul_add,Matrix.add_mul,pe]; abel
  map_smul' a x := by
    apply Subtype.ext
    have pe : piece w 0 (a • x.val) = a • piece w 0 x.val := by
      ext i j; simp [piece]; try split <;> simp
    simp only [Submodule.coe_smul_of_tower,adjDiff,Matrix.mul_smul,Matrix.smul_mul,pe,
      smul_sub,smul_add,RingHom.id_apply, Submodule.coe_smul]

lemma levi_decomp [Infinite k] (h : GroupData G) (hw : co G w)
    {t : M k n} (ht : t ∈ G) (ne : ev t (bracketDet k w) ≠ 0) {v : M k n} (hv : lie G v) :
    ∃ y, lie G y ∧ ∃ u, lie G u ∧ block w u ∧ t*v = y*t-t*y+t*u := by
  have eq (a : tangentSpace G h) :
      (bracketMatrix w t).mulVec (coords a.val) = coords (t*(derivMap h hw ht a).val) := by
    rw [bracketMul]
    change _ = coords (t*(adjDiff t a.val + piece w 0 a.val))
    rw [Matrix.mul_add, adjDiff_mul (h.det ht)]
  rw [evalBD] at ne
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
  have inj : Function.Injective (derivMap h hw ht) := by
    intro a b e
    have ee := Matrix.mulVec_injective_of_isUnit hu
      (show (bracketMatrix w t).mulVec (coords a.val) = _ from
        (eq a).trans (by rw [e,← eq b]))
    exact Subtype.ext (Matrix.ext fun i j => congrFun ee (i,j))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨v,hv⟩
  have ey : adjDiff t y.val + piece w 0 y.val = v := congrArg Subtype.val hy
  refine ⟨_,y.property,_,lieWeight h hw y.property 0,?_,?_⟩
  · intro i j he; simp [piece,he,sub_eq_zero]
  · rw [← ey,Matrix.mul_add,adjDiff_mul (h.det ht)]

lemma sweepLevi [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hw : co G w) (f : P k n) : zero (sweep G (blocks G w) ad) f → zero G f := by
  have hb := irr_block h hi hc hw
  have hj := irr_conj hi (units_sub h (Set.Subset.refl _)) hb (fun _ hu => h.det hu.1)
  have ss : sweep G (blocks G w) ad ⊆ G := by
    rintro _ ⟨g,hg,t,ht,rfl⟩
    exact prodG h (prodG h hg ht.1) (h.group _ hg).2.1
  apply path_dense (S := sweep G (blocks G w) ad)
    ⟨_,1,h.one,1,(blk_data h).one,rfl⟩ ss hi hj _ f
  intro p hp
  unfold WG.zero at hp
  push Not at hp
  obtain ⟨_,⟨g,hg,t,ht,rfl⟩,hn⟩ := hp
  obtain ⟨l,q,hq⟩ := (((ratMat.const g).mul ratMat.id).mul (ratMat.const g⁻¹)).ev p
  have hq' : ¬zero (blocks G w) q := fun hz => by
    have he := hz t ht
    rw [← ev_self,hq t (h.det ht.1)] at he
    exact (mul_ne_zero ((h.det ht.1).pow l).ne_zero (show ev (g*t*g⁻¹) p ≠ 0 by
      rw [ev_self]; exact hn)) he
  have hnz : ¬zero (blocks G w) (q*bracketDet k w) :=
    fun hv => (hb _ _ hv).elim hq' (regularBD hw)
  unfold WG.zero at hnz; push Not at hnz
  obtain ⟨s,hs,hs'⟩ := hnz
  rw [← ev_self,map_mul,hq s (h.det hs.1)] at hs'
  have hn' := right_ne_zero_of_mul (left_ne_zero_of_mul hs')
  refine ⟨_,⟨g,hg,s,hs,rfl⟩,hn',?_⟩
  intro v hv
  obtain ⟨y,hy,u,hu,hd,e⟩ :=
    levi_decomp h hw hs.1 (right_ne_zero_of_mul hs') (path_back h hg hs.1 hv)
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hs.1)] at e
  have hle : lie (blocks G w) u := lie_levi h hi hc hw hu hd
  have hj' := point_ad h (path_point h hg hy) (path_unit (h.det hg) _) (path_point (blk_data h) hs hle)
  unfold ad at hj'
  rw [path_conj (h.det hg),← e] at hj'
  have hgv : g*ad g⁻¹ v*g⁻¹ = v := ad_right (h.det hg) v
  rw [hgv] at hj'
  exact hj'

lemma normal_curve (h : GroupData G) (hm : maxT G) (hi : irred S) (he : 1 ∈ S)
    (ha : ∀ z ∈ S, normal G z) (x : M k n) (hx : x ∈ S) : T G x := by
  apply hm x (ha x hx).1
  intro t ht
  have hz : x*t-t*x = 0 := by
    ext i j
    rw [comm_entry ht.2,Matrix.zero_apply]
    by_cases hne : t j j = t i i
    · rw [hne,sub_self,mul_zero]
    have hn : zero S (MvPolynomial.X (i,j) * MvPolynomial.X (i,i)) := by
      intro u hu
      simp only [map_mul,MvPolynomial.eval_X,coords]
      by_cases h1 : u i j = 0
      · rw [h1,zero_mul]
      by_cases h2 : u i i = 0
      · rw [h2,mul_zero]
      exact (hne ((normal_entry h ⟨u,ha _ hu⟩ ⟨t,ht⟩ h1).symm.trans
        (normal_entry h ⟨u,ha _ hu⟩ ⟨t,ht⟩ h2))).elim
    rcases hi _ _ hn with hl|hr
    · have e := hl _ hx
      simp only [MvPolynomial.eval_X,coords] at e
      rw [e,zero_mul]
    · have e := hr _ he; simp [coords] at e
  exact sub_eq_zero.mp hz

lemma conjugateT [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {c : M k n} (hu : IsUnit c.det)
    (hw : ∀ a : kˣ, ad c (pt w a) ∈ G) :
    ∃ z ∈ G, ∀ a : kˣ, T G (ad (z*c) (pt w a)) := by
  let H := ad c⁻¹ '' G
  have hv : IsUnit (c⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu))
  have s : GroupData H := ad_group h hv
  have sj : irred H := irr_ad hi (units_sub h (Set.Subset.refl _)) _
  have sc : closed H := closed_ad hc hv
  have sw : co H w := fun a => ⟨_,hw a,ad_left hu _⟩
  obtain ⟨f,hf,ho⟩ := regular_open h hi hc ht hm h hi (Set.Subset.refl _) (fun t h => h.1)
    (Set.Subset.refl _) hc
  have hv' : ¬zero (sweep H (blocks H w) ad) (conj c f) := by
    intro hh
    have e := sweepLevi s sj sc sw _ hh
    apply hf
    intro x hx
    have hh := e _ ⟨x,hx,rfl⟩
    rwa [← ev_self,conj_eval,ad_right hu,ev_self] at hh
  unfold WG.zero at hv'; push Not at hv'
  obtain ⟨_,⟨g,hg,t,ht',rfl⟩,hn⟩ := hv'
  rw [← ev_self,conj_eval] at hn
  have mem {y} (hy : y ∈ H) : ad c y ∈ G := by
    obtain ⟨b,hb,rfl⟩ := hy; rwa [ad_right hu]
  obtain ⟨u,ug,d,dd,ed⟩ := ho _ (mem (prodG s (prodG s hg ht'.1)
    (s.group _ hg).2.1)) hn
  let z := u⁻¹ * ad c g
  have hz : z ∈ G := prodG h (h.group _ ug).2.1 (mem hg)
  have hq := (h.det hz).mul hu
  let q := z*c
  have hq' : IsUnit q.det := by rw [show q = z*c from rfl, Matrix.det_mul]; exact hq
  have eq : ad q t = d := by
    have e1 : q = u⁻¹*(c*g) := by
      unfold q z ad
      rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ hu]
    change ad u d = ad c (ad g t) at ed
    rw [e1, ad_mul,ad_mul,← ed,ad_left (h.det ug)]
  have normal' : ∀ x ∈ ad q '' Set.range (pt w : kˣ → M k n), normal G x := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    have ex : ad q (pt w a) ∈ G := by
      rw [show q = z*c from rfl,ad_mul]
      exact prodG h (prodG h hz (hw a)) (h.group _ hz).2.1
    have cm : pt w a * t = t * pt w a := by
      ext i j
      rw [pt,Matrix.diagonal_mul,Matrix.mul_diagonal]
      by_cases he : w i = w j
      · rw [he,mul_comm]
      rw [ht'.2 _ _ he,mul_zero,zero_mul]
    have e2 : ad (ad q (pt w a)) d = d := by
      rw [← eq,ad,show ad q (pt w a) * ad q t = ad q t * ad q (pt w a) from ?_,
        Matrix.mul_nonsing_inv_cancel_right _ _ (h.det ex)]
      unfold ad
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hq', Matrix.nonsing_inv_mul_cancel_left _ _ hq',
        ← Matrix.mul_assoc (pt w a),cm,Matrix.mul_assoc t]
    exact regular_normal h ht hm ex dd.1.2 (discr_Cartan dd.2)
      (by rw [e2];exact dd.1.2) (by rw [e2]; exact discr_Cartan dd.2)
  have one : (1 : M k n) ∈ ad q '' Set.range (pt w : kˣ → M k n) := by
    have ep : pt w (1 : kˣ) = 1 := by ext; simp [pt,diagonal_apply,Matrix.one_apply]
    exact ⟨_,Set.mem_range_self 1,by rw [ad,ep,mul_one,Matrix.mul_nonsing_inv _ hq']⟩
  exact ⟨z,hz,fun a => normal_curve h hm
    (irr_ad (irr_pt w) (units_sub s (Set.range_subset_iff.mpr sw)) _) one normal'
    _ ⟨_,Set.mem_range_self a,rfl⟩⟩

variable {v : Fin n → ℤ}

-- Leading coefficient argument adapted from LiuWeyl.WC.lower_block_one,
-- Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Flags.
open Polynomial in
lemma leading [Infinite k] (h : GroupData G) (hv : co G v)
    {u : M k n} (hu : u ∈ G) (hl : Lower v u) (hn : u ≠ 1) :
    ∃ (y : M k n) (i j : Fin n), lie G y ∧ y i j ≠ 0 ∧ v i < v j ∧ u i j ≠ 0 := by
  obtain ⟨i,j,hij,hh⟩ := minimum_weight (-v) (sub_ne_zero.mpr hn)
  have hvij : v i < v j := lt_of_not_ge fun hle => hij (sub_eq_zero.mpr (hl i j hle))
  have hne : i ≠ j := fun he => hvij.ne (congrArg v he)
  let d := (v j - v i).toNat
  have hpos : 0 < d := by unfold d;omega
  let y : M k n := Matrix.of fun r s => if v s - v r = v j - v i then u r s else 0
  have hlie : lie G y := by
    apply lie_at_order (curve_point h hv hu hl) hpos
    apply eq_jet.mpr
    intro r s l hlt
    simp only [WN.curve,WG.line,Matrix.of_apply,Matrix.map_apply,map_add,map_mul,
      expand_C,expand_X,y]
    by_cases hrs : r = s
    · subst s
      simp [hl r r le_rfl,(sub_pos.mpr hvij).ne]
    rw [Matrix.one_apply_ne hrs,map_zero,zero_add]
    by_cases he : v s - v r = v j - v i
    · rw [ite_eq_left he,he]
    rw [ite_eq_right he,map_zero,zero_mul,coeff_zero,coeff_C_mul_X_pow]
    by_cases hlow : v s - v r < v j - v i
    · have hzero := hh r s (by simp only [Pi.neg_apply];omega)
      rw [Matrix.sub_apply,Matrix.one_apply_ne hrs,sub_zero] at hzero
      simp [hzero]
    unfold d at hlt
    exact ite_eq_right (by omega)
  have he : u i j ≠ 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne,sub_zero] at hij
    exact hij
  exact ⟨y,i,j,hlie,by simpa [y] using he,hvij,he⟩

def NegSub (G : Set (M k n)) (v w : Fin n → ℤ) :=
  ∀ y, lie G y → ∀ i j, y i j ≠ 0 → v i < v j → w i < w j

lemma reduce_other {x : M k n} (he : OpenCell v x) (hx : High w 0 x) :
    High w 0 (reduce v x) := by
  intro i j hij
  rw [reduce,Matrix.of_apply]
  split
  next h =>
    let a := principal v i x
    have hu : IsUnit a := (Matrix.isUnit_iff_isUnit_det _).mpr (he i)
    letI := hu.invertible
    have ht : a.BlockTriangular (fun z => -w z.val) := by
      intro r s hrs
      exact hx r.val s.val (sub_neg.mpr (neg_lt_neg_iff.mp hrs))
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
      (i := (⟨i,le_rfl⟩ : Cut v i)) (j := ⟨j,h⟩) (neg_lt_neg (sub_neg.mp hij))
  next => rfl

def parabolic (G : Set (M k n)) (w : Fin n → ℤ) :=
  {x ∈ G | High w 0 x}

lemma irr_parabolic [Infinite k] (h : GroupData G) (hi : irred G)
    (hc : closed G) (hw : co G w) : irred (parabolic G w) := by
  have e : parabolic G w = reduce w '' cell G w := by
    ext x; constructor
    · rintro ⟨hx,hh⟩
      obtain ⟨hu,hv,_⟩ := h.group _ hx
      have hu' := (h.group _ hv).1
      have hh' := hh.inv hu
      exact ⟨_,⟨hv,minor_ne.mp (hh'.minor_unit hu')⟩,by
        rw [reduceHigh hh' hu',Matrix.nonsing_inv_nonsing_inv _ (h.det hx)]⟩
    · rintro ⟨a,⟨ha,hp⟩,rfl⟩
      exact ⟨reduceMem h hc hw ha hp,reduce_high _ _⟩
  rw [e]
  exact frac_image (irr_cell h hi) fracReduce
lemma highOne (v : Fin n → ℤ) : High v 0 (1 : M k n) :=
  fun i j e => Matrix.one_apply_ne (fun h => (sub_neg.mp e).ne (congrArg v h))

lemma transferHigh [Infinite k] (h : GroupData G) (hi : irred G)
    (hc : closed G) (hw : co G w) (hv : co G v)
    (ht : NegSub G v w) {x} (hx : x ∈ G) (hp : High w 0 x) : High v 0 x := by
  intro i j hij
  let f := cellPoly v (1 : M k n)
  have doOpen (a) (hg : a ∈ G) (ha : High w 0 a) (ho : OpenCell v a) : High v 0 a := by
    have gm := reduceMem h hc hv hg ho
    have q := reduce_lower ho
    have hh : High w 0 (reduce v a * a) := (reduce_other ho ha).mul ha
    have e : reduce v a * a = 1 := by
      by_contra hn
      obtain ⟨z,u,l,hl,hnz,hv',hn'⟩ := leading h hv (prodG h gm hg) q hn
      exact hn' (hh u l (sub_neg.mpr (ht _ hl _ _ hnz hv')))
    have ee : a = (reduce v a)⁻¹ := (Matrix.inv_eq_right_inv e).symm
    exact ee.symm ▸ (reduce_high v a).inv (h.group _ gm).1
  have hn : ¬zero (parabolic G w) f := by
    intro hh
    exact (cell_open v (1 : M k n) 1).mpr (by simpa using open_cell_one (E:=k) v)
      (hh 1 ⟨h.one,highOne w⟩)
  have hz : zero {z ∈ parabolic G w | ev z f ≠ 0}
      (MvPolynomial.X (i,j) : P k n) := by
    rintro a ⟨⟨hg,ha⟩,ho⟩
    rw [MvPolynomial.eval_X]
    have op : OpenCell v a := by
      simpa only [f,ev_self,cell_open,one_mul] using ho
    exact doOpen a hg ha op i j hij
  exact (show x i j = 0 by
    simpa only [MvPolynomial.eval_X,coords] using
      irr_cut (irr_parabolic h hi hc hw) hn hz x ⟨hx,hp⟩)

lemma lower_of_deep {x : M k n} (hd : deep (-w) 1 x) : Lower w x := by
  simpa only [neg_neg] using hd.lo (by decide)

lemma deep_of_lower {x : M k n} (hl : Lower w x) : deep (-w) 1 x := by
  apply deep.of_entry
  intro i j e
  simp only [Pi.neg_apply] at e
  exact hl i j (by omega)

lemma transferLower [Infinite k] (h : GroupData G) (hc : closed G)
    (hw : co G w) (hv : co G v)
    (ht : NegSub G v w)
    {x} (hx : x ∈ G) (hl : Lower v x) (tri : High (-w) 0 x) : Lower w x := by
  have rayE : WC.ray (-w) x 0 = 1 := by
    by_contra hn
    have ly : Lower v (WC.ray (-w) x 0) := by
      intro i j e
      apply sub_eq_zero.mp
      rw [← Matrix.sub_apply,WC.ray_entry tri,Matrix.sub_apply,hl i j e,sub_self,ite_self]
    obtain ⟨y,i,j,hy,hy',lt,hn'⟩ :=
      leading h hv (ray_limit h hc (h.co_neg hw) hx tri) ly hn
    have le := ht _ hy i j hy' lt
    exact hn' (blk_ray tri i j (by simpa only [Pi.neg_apply,ne_eq,neg_inj] using le.ne))
  intro i j hij
  by_cases he : w i = w j
  · have he' := congrArg (fun a : M k n => a i j) rayE
    simpa [WC.ray,he] using he'
  rw [tri i j (by simp only [Pi.neg_apply];omega),Matrix.one_apply_ne (fun H => he (congrArg w H))]

lemma high_lower [Infinite k] (h : GroupData G) (hi : irred G)
    (hc : closed G) (hw : co G w) (hv : co G v)
    (h1 : NegSub G v w) (h2 : NegSub G (-w) (-v)) {x}
    (hx : x ∈ G) (hl : Lower v x) : Lower w x :=
  transferLower h hc hw hv h1 hx hl
    (transferHigh h hi hc (h.co_neg hv) (h.co_neg hw) h2 hx
      ((deep_of_lower hl).hi (by decide)))

lemma openPull {x z : M k n} (hx : OpenCell w (x*z)) (hz : High (-w) 0 z) :
    OpenCell w x := by
  intro i
  have hh : High w 0 z.transpose := by
    intro i j he; exact hz j i (by simp only [Pi.neg_apply];omega)
  have eq (u : M k n) : principal w i u.transpose = (principal w i u).transpose := rfl
  have h := hx i
  rw [← Matrix.det_transpose,← eq,Matrix.transpose_mul,hh.principal_mul,Matrix.det_mul,
    eq x,Matrix.det_transpose] at h
  exact isUnit_of_mul_isUnit_right h

lemma genericU [Infinite k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hw : co G w) (hv : co G v)
    (ht : NegSub G (-v) (-w)) {y : M k n} (hy : y ∈ G) :
    ∃ u ∈ G, deep w 1 u ∧ OpenCell v (y*u) := by
  obtain ⟨d,q,hq⟩ := ratMat.inv.ev (cellPoly (-w) (1 : M k n))
  dsimp only at hq
  have h1 : ¬zero G q := by
    intro he
    have hz := he 1 h.one
    rw [← ev_self,hq _ (h.det h.one),Matrix.det_one,one_pow,one_mul,inv_one,ev_self] at hz
    exact (cell_open (-w) (1 : M k n) 1).mpr
      (by rw [one_mul]; exact open_cell_one _) hz
  have h2 : ¬zero G (cellPoly v y) := by
    intro he
    exact (cell_open v y y⁻¹).mpr (by rw [Matrix.mul_nonsing_inv _ (h.det hy)]; exact open_cell_one _) (he _ (h.group _ hy).2.1)
  have hz : ¬zero G (q * cellPoly v y) := fun H => (hi _ _ H).elim h1 h2
  unfold WG.zero at hz; push Not at hz
  obtain ⟨g,hg,hz⟩ := hz
  rw [map_mul] at hz
  have hq' := left_ne_zero_of_mul hz
  rw [← ev_self,hq _ (h.det hg),mul_ne_zero_iff,ev_self,cell_open,one_mul] at hq'
  have open' := (cell_open v y g).mp (right_ne_zero_of_mul hz)
  have gg := (h.group _ hg).2.1
  let r := reduce (-w) g⁻¹
  have hr : r ∈ G := reduceMem h hc (h.co_neg hw) gg hq'.2
  have hr' : High (-v) 0 r :=
    transferHigh h hi hc (h.co_neg hw) (h.co_neg hv) ht hr (reduce_high _ _)
  have low : Lower (-w) (r*g⁻¹) := reduce_lower hq'.2
  have e : ((r*g⁻¹)⁻¹)*r = g := by
    rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (h.det hg),
      Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hr)]
  refine ⟨_,(h.group _ (prodG h hr gg)).2.1,?_,openPull (z:=r) ?_ hr'⟩
  · simpa only [neg_neg] using deep_of_lower low.inv
  · rwa [Matrix.mul_assoc,e]

lemma rationalGeneric {F : Type} [Field F] [Algebra F k] [Infinite F] [Normal F k]
    [IsAlgClosed k] {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
    (h : Frame σ G w) (p : ℕ) [Fact p.Prime] [CharP k p]
    (frob : ∀ l, ∀ x ∈ G, fr p l x ∈ G)
    (hi : irred G) (hc : closed G) (hv : co G v)
    (ht : NegSub G (-v) (-w)) {y : M k n} (hy : y ∈ G) :
    ∃ a ∈ G, rationalPt σ a ∧ OpenCell v (y*a) := by
  obtain ⟨u,hu,du,op⟩ := genericU h.grp hi hc h.co hv ht hy
  by_contra! hn
  have z : zero (fixedU σ G w) (cellPoly v y) := by
    rintro a ⟨ha,_,ra⟩
    exact not_ne_iff.mp fun e => hn a ha ra ((cell_open v y a).mp e)
  exact (cell_open v y u).mpr op ((h.dense p frob hu du).2 _ z)

def graded (v w : Fin n → ℤ) (m : ℤ) (x : M k n) :=
  ∀ i j, v i - w j < m → x i j = 0

def Aligns (v w : Fin n → ℤ) (q : M k n) :=
  ∀ a : kˣ, ad q (pt w a) = pt v a

lemma graded.prod {z : Fin n → ℤ} {x y : M k n} {a b : ℤ} (hx : graded v w a x)
    (hy : graded w z b y) : graded v z (a+b) (x*y) := by
  intro i j he
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases t : v i - w u < a
  · rw [hx i u t,zero_mul]
  rw [hy u j (by omega),mul_zero]

lemma Aligns.rev {q : M k n} (h : Aligns v w q) (hu : IsUnit q.det) :
    Aligns w v q⁻¹ := by
  intro a; rw [← h a,ad_left hu]

lemma Aligns.eqs [Infinite k] {q : M k n} (h : Aligns v w q) (hu : IsUnit q.det)
    (i j : Fin n) (hne : q i j ≠ 0) : v i = w j := by
  apply zpow_eq_ext (k:=k)
  intro a
  have e : pt v a * q = q * pt w a := by
    rw [← h a,ad, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  have he := congrArg (fun t : M k n => t i j) e
  simp only [pt,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  apply mul_right_cancel₀ hne
  rw [he,mul_comm]

lemma Aligns.gd [Infinite k] {q : M k n} (h : Aligns v w q) (hu : IsUnit q.det) :
    graded v w 0 q :=
  fun i j he => Classical.byContradiction fun hn => (sub_neg.mp he).ne (h.eqs hu _ _ hn)

lemma weightChoice [Infinite k] {q : M k n} (h : ∀ a : kˣ, T G (ad q (pt w a)))
    (hu : IsUnit q.det) : ∃ v, co G v ∧ Aligns v w q := by
  have ex (i) : ∃ j, q i j ≠ 0 := by
    by_contra! hn
    exact hu.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hn)
  choose l hl using ex
  have he (a : kˣ) : ad q (pt w a) = pt (fun i => w (l i)) a := by
    have e : ad q (pt w a)*q = q * pt w a := Matrix.nonsing_inv_mul_cancel_right _ _ hu
    have eq := WY.diag_eq (h a).2
    rw [eq] at e ⊢
    apply congrArg Matrix.diagonal
    funext i
    have hh := congrArg (fun t : M k n => t i (l i)) e
    simp only [pt,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    apply mul_right_cancel₀ (hl i)
    exact hh.trans (mul_comm _ _)
  exact ⟨_,fun a => (he a) ▸ (h a).1, he⟩

structure Aligned (v w : Fin n → ℤ) (q : M k n) : Prop where
  unit : IsUnit q.det
  fst : graded v w 0 q
  snd : graded w v 0 q⁻¹

lemma Aligned.rev {q : M k n} (h : Aligned v w q) : Aligned w v q⁻¹ :=
  ⟨(Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h.unit)),h.snd,
    by rw [Matrix.nonsing_inv_nonsing_inv _ h.unit]; exact h.fst⟩

lemma Aligned.conj {q x : M k n} (h : Aligned v w q) (m : ℤ) (hx : High w m x) :
    High v m (ad q x) := by
  have a : graded w w m x := hx
  have e := (h.fst.prod a).prod h.snd
  rw [zero_add,add_zero] at e
  exact e

lemma Aligned.eqv {q x : M k n} (h : Aligned v w q) (m : ℤ) :
    High w m x ↔ High v m (ad q x) :=
  ⟨h.conj m,fun e => by have := h.rev.conj m e; rwa [ad_left h.unit] at this⟩

lemma Aligned.eqvD {q x : M k n} (h : Aligned v w q) :
    deep w 1 x ↔ deep v 1 (ad q x) := by
  have e : ad q (x-1) = ad q x - 1 := by
    rw [ad,ad,mul_sub,sub_mul,mul_one,Matrix.mul_nonsing_inv _ h.unit]
  unfold deep; rw [h.eqv 1,e]

lemma sepLower {F : Type} [Field F] [Algebra F k] {x a : M k n}
    (h : Aligned v w (x*a)) (hx : Lower v x) (ha : sep F a) : sep F x := by
  let E := separableClosure F k
  have ne : (1 : k) ∉ (⊥ : Submodule E k) := by simp
  obtain ⟨l,hl,_⟩ := Submodule.exists_le_ker_of_notMem ne
  let f := (l 1)⁻¹ • l
  have hf : f 1 = 1 := by simp [f,hl]
  let y : M k n := Matrix.of fun i j => (f (x i j)).val
  have hy : Lower v y := by
    intro i j hi
    rw [show y i j = (f (x i j)).val from rfl,hx _ _ hi,Matrix.one_apply]
    split <;> simp [hf]
  have e : graded v w 0 (y*a) := by
    intro i j he
    have hh := h.fst i j he
    have eq (z : k) (b : k) (hb : b ∈ E) : (f (z*b)).val = (f z).val * b := by
      let b' : E := ⟨b,hb⟩
      rw [mul_comm]
      change (f (b' • z)).val = _
      rw [map_smul,smul_eq_mul, mul_comm]; rfl
    have ef := congrArg (fun z => (f z).val) hh
    rw [Matrix.mul_apply,map_sum,map_zero] at ef
    change (algebraMap E k) (∑ t, f (x i t * a t j)) = (algebraMap E k) 0 at ef
    rw [map_sum,map_zero] at ef
    rw [Matrix.mul_apply,← ef]
    exact Finset.sum_congr rfl fun t _ => (eq _ _ (ha t j)).symm
  have e' := e.prod h.snd
  have hu : IsUnit a.det := by
    have hu := h.unit
    rw [Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  rw [Matrix.mul_inv_rev,← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu] at e'
  have eh : y = x := hy.unique hx e'
  rw [← eh];exact fun i j => (f (x i j)).property

lemma chooseLower {F : Type} [Field F] [Algebra F k] [Infinite F] [Normal F k]
    [IsAlgClosed k] {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
    (h : Frame σ G w) (p : ℕ) [Fact p.Prime] [CharP k p]
    (frob : ∀ l, ∀ x ∈ G, fr p l x ∈ G)
    (hi : irred G) (hc : closed G) (hv : co G v)
    (ht : NegSub G (-v) (-w)) {y c : M k n} {e : Fin n → ℤ} (hy : y ∈ G)
    (hcu : IsUnit c.det) (hc' : sep F c) (he : Aligns v e (y*c)) :
    ∃ a ∈ G, rationalPt σ a ∧ ∃ u ∈ G, Lower v u ∧ sep F u ∧ Aligned v e (u*(a⁻¹*c)) := by
  obtain ⟨a,ha,ra,ho⟩ := rationalGeneric h p frob hi hc hv ht hy
  let r := reduce v (y*a)
  have hr : r ∈ G := reduceMem h.grp hc hv (prodG h.grp hy ha) ho
  have high : High v 0 r := reduce_high _ _
  have low : Lower v (r*(y*a)) := reduce_lower ho
  have hu : IsUnit (y*c).det := by rw [Matrix.det_mul]; exact (h.grp.det hy).mul hcu
  have q : Aligned v e (r*(y*a)*(a⁻¹*c)) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ (h.grp.det ha)]
    refine ⟨by rw [Matrix.det_mul]; exact (h.grp.det hr).mul hu,?_,?_⟩
    · exact graded.prod (w := v) (a:=0) (b:=0) high (he.gd hu)
    rw [Matrix.mul_inv_rev]
    have hui := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu))
    exact graded.prod (w := v) (a:=0) (b:=0) ((he.rev hu).gd hui)
      (high.inv (h.grp.group _ hr).1)
  exact ⟨a,ha,ra,_,prodG h.grp hr (prodG h.grp hy ha),low,
    sepLower q low ((ra.inv (h.grp.group _ ha).1).1.mul hc'),q⟩

lemma ad_mem (h : GroupData G) {x y : M k n} (hx : x ∈ G) (hy : y ∈ G) :
    ad x y ∈ G := prodG h (prodG h hx hy) (h.group _ hx).2.1
end Lin
namespace Roots
variable {G : Subgroup (M k n)ˣ}
def Integral (G : Subgroup (M k n)ˣ) :=
  ∃ S : Set (MvPolynomial (SatakeData.Bi n) ℤ), ∀ x, x ∈ G ↔ ICv.good S x

lemma Integral.map (hi : Integral G) (φ : k →+* k) :
    ∀ x ∈ SatakeData.mats G, φ.mapMatrix x ∈ SatakeData.mats G := by
  obtain ⟨S,hs⟩ := hi
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨ICv.mp φ x, (hs _).mpr (ICv.go φ ((hs x).mp hx)),rfl⟩

variable {F : Type} [Field F] [Algebra F k] {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
lemma ga_idx (g : k ≃ₐ[F] k) (x : M k n) (i j) :
    ga σ g x (σ g i) (σ g j) = g (x i j) := by
  simp [ga_apply]

lemma pneg (x y : SatakeData.Lattice r) : SatakeData.pairing (-x) y = -SatakeData.pairing x y := by
  simp [SatakeData.pairing,Finset.sum_neg_distrib]

end Roots
end
end RParIntegral100
end

section
namespace USieg
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan RParIntegral100
noncomputable section
variable {n r : ℕ} {F k : Type} [Field F] [Field k] [Algebra F k]
    {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
    {v e : Fin n → ℤ} {x c : M k n}

def Columns (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (c : M k n) : Prop :=
  ∀ g i j, c (σ g i) j = g (c i j)

lemma Columns.act (hc : Columns σ c) (g : k ≃ₐ[F] k) (x : M k n) (i j : Fin n) :
    (ga σ g x * c) (σ g i) j = g ((x*c) i j) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, ←Equiv.sum_comp (σ g)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RParIntegral100.Roots.ga_idx, hc g l j, map_mul]

lemma Columns.mul (hc : Columns σ c) (hx : rationalPt σ x) : Columns σ (x*c) := by
  intro g i j
  simpa only [hx.2 g] using hc.act g x i j

lemma Columns.rational (hc : Columns σ c) (hu : IsUnit c) (hs : RParIntegral100.sep F c)
    (hxc : Columns σ (x*c)) (hsep : RParIntegral100.sep F (x*c)) : rationalPt σ x := by
  constructor
  · have h := hsep.mul (hs.inv hu)
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)] at h
  intro g
  apply hu.mul_right_cancel
  ext i j
  obtain ⟨i,rfl⟩ := (σ g).surjective i
  rw [hc.act,hxc g i j]

lemma Columns.lower_fixed (hc : Columns σ c) (hv : ∀ g i, v (σ g i) = v i)
    {u : M k n} (hu : Lower v u) (h : RParIntegral100.Aligned v e (u*c)) (g : k ≃ₐ[F] k) :
    ga σ g u = u := by
  have hl : Lower v (ga σ g u) := by
    intro i j hj
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    obtain ⟨j,rfl⟩ := (σ g).surjective j
    rw [hv,hv] at hj
    rw [RParIntegral100.Roots.ga_idx,hu i j hj]
    simp [Matrix.one_apply]
  have he : graded v e 0 (ga σ g u * c) := by
    intro i j hj
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    rw [hv] at hj
    rw [hc.act, h.fst i j hj, map_zero]
  have hdet : IsUnit c.det := by
    have hh := h.unit
    rw [Matrix.det_mul] at hh
    exact isUnit_of_mul_isUnit_right hh
  apply hl.unique hu
  have hr := he.prod h.snd
  rw [Matrix.mul_inv_rev, ←Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet] at hr
  exact hr

lemma aligns_of_rel (hr : Rel v e x) (hu : IsUnit x.det) : Aligns v e x := by
  intro t
  have he : x * pt e t = pt v t * x := by
    ext i j
    rw [pt,pt, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hx : x i j = 0
    · rw [hx, mul_zero, zero_mul]
    rw [hr _ _ hx,mul_comm]
  rw [WC.ad,he,Matrix.mul_nonsing_inv_cancel_right _ _ hu]

lemma rel_mul {d : Fin n → ℤ} {y : M k n} (hx : Rel v e x) (hy : Rel e d y) :
    Rel v d (x*y) := by
  intro i j hn
  by_contra he
  apply hn
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hz : x i l = 0
  · rw [hz,zero_mul]
  have h : y l j = 0 := by
    by_contra hh
    exact he ((hx i l hz).trans (hy l j hh))
  rw [h,mul_zero]

def matchBlock (v e : Fin n → ℤ) (x : M k n) : M k n :=
  Matrix.of fun i j => if v i = e j then x i j else 0

lemma Columns.matchBlock (hc : Columns σ c) (hv : ∀ g i, v (σ g i) = v i) (e : Fin n → ℤ) :
    Columns σ (USieg.matchBlock v e c) := by
  intro g i j
  by_cases h : v i = e j <;> simp [USieg.matchBlock,hv,hc g i j,h]

lemma matchBlock_sep (hc : RParIntegral100.sep F c) (v e : Fin n → ℤ) :
    RParIntegral100.sep F (matchBlock v e c) := by
  intro i j
  rw [matchBlock, Matrix.of_apply]
  split
  · exact hc i j
  exact zero_mem _

lemma matchBlock_rel (v e : Fin n → ℤ) (x : M k n) : Rel v e (matchBlock v e x) := by
  intro i j h
  by_contra he
  exact h (by simp [matchBlock,he])

lemma matchBlock_mul {p q : M k n} (hp : High v 0 p) (hq : Rel v e q) :
    WC.ray v p 0 * q = matchBlock v e (p*q) := by
  ext i j
  rw [Matrix.mul_apply,matchBlock,Matrix.of_apply, Matrix.mul_apply]
  by_cases he : v i = e j
  · rw [ite_eq_left he]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hz : q l j = 0
    · rw [hz,mul_zero,mul_zero]
    simp [WC.ray,hq l j hz,he]
  rw [ite_eq_right he]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hz : q l j = 0
  · rw [hz,mul_zero]
  have hne : v i ≠ v l := fun h => he (h.trans (hq l j hz))
  rcases hne.lt_or_gt with hl | hl
  · simp [WC.ray,hp i l (sub_neg.mpr hl)]
  simp [WC.ray,show (v i-v l).toNat ≠ 0 by omega]

lemma exact_align [Infinite k] {G : Set (M k n)} (hG : GroupData G)
    (hclosed : WG.closed G) (hv : co G v)
    (hσ : ∀ g i, v (σ g i) = v i)
    (hc : Columns σ c) (hu : IsUnit c.det) (hs : RParIntegral100.sep F c)
    {z : M k n} (hz : z ∈ G) (hze : Aligns v e (z*c))
    (hx : x ∈ G) (hr : rationalPt σ x) (ha : RParIntegral100.Aligned v e (x*c)) :
    ∃ y ∈ G, rationalPt σ y ∧ Aligns v e (y*c) := by
  let p := x*z⁻¹
  have hp : p ∈ G := (hG.group _ hx).2.2 _ (hG.group _ hz).2.1
  have hzc : IsUnit (z*c).det := by
    rw [Matrix.det_mul]
    exact (hG.det hz).mul hu
  have hp' : High v 0 p := by
    have gg := hze.rev hzc
    have hu' := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hzc))
    have hh := ha.fst.prod (gg.gd hu')
    rw [Matrix.mul_inv_rev,←Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _ hu] at hh
    exact hh
  let y := WC.ray v p 0 * z
  have hy : y ∈ G := (hG.group _ (WC.ray_limit hG hclosed hv hp hp')).2.2 _ hz
  have ey : y*c = matchBlock v e (x*c) := by
    rw [show y = _ from rfl, Matrix.mul_assoc,
      matchBlock_mul hp' (hze.eqs hzc)]
    rw [show p = _ from rfl,←Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ (hG.det hz)]
  have hcy : Columns σ (y*c) := ey.symm ▸ (hc.mul hr).matchBlock hσ e
  have hsy : RParIntegral100.sep F (y*c) := ey.symm ▸ matchBlock_sep (hr.1.mul hs) v e
  refine ⟨y,hy,hc.rational ((Matrix.isUnit_iff_isUnit_det _).mpr hu) hs hcy hsy,?_⟩
  refine aligns_of_rel (ey.symm ▸ matchBlock_rel _ _ _) ?_
  rw [Matrix.det_mul]
  exact (hG.det hy).mul hu

end
end USieg
end

section
namespace USieg
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan RParIntegral100
noncomputable section
variable {n r : ℕ} {F k : Type} [Field F] [Field k] [Algebra F k]
    {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
    {v e : Fin n → ℤ} {x c : M k n} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {a b h : Lattice r}

lemma make_frame (hm : model G w D) (hi : RParIntegral100.Roots.Integral G)
    (ho : IsOpen (σ.ker : Set (k ≃ₐ[F] k)))
    (hp : ∀ g : k ≃ₐ[F] k, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hh : ∀ g i, grade w h (σ g i) = grade w h i) :
    RParIntegral100.Frame σ (mats G) (grade w h) := by
  refine ⟨group G,hm.grade_co h,hh,?_,ho⟩
  intro g x hx
  obtain ⟨z,hz,eq⟩ := hi.map g.toRingEquiv.toRingHom x hx
  obtain ⟨y,hy,hy'⟩ := hp g z hz
  refine ⟨y,hy,?_⟩
  ext i j
  obtain ⟨i,rfl⟩ := (σ g).surjective i
  obtain ⟨j,rfl⟩ := (σ g).surjective j
  rw [hy',eq,RParIntegral100.Roots.ga_idx]; rfl

variable [IsAlgClosed k]

lemma dominant_align (hm : model G w D) (h : Lattice r)
    (hu : IsUnit c.det) (he : ∀ t : kˣ, WC.ad c (pt e t) ∈ mats G) :
    ∃ b : Lattice r, Dominant D h b ∧ ∃ z ∈ mats G, Aligns (grade w b) e (z*c) := by
  obtain ⟨x,hx,ht⟩ := conjugateT (group G) hm.irreducible hm.isClosed hm.param hm.maximal hu he
  have hx' : IsUnit (x*c).det := by
    rw [Matrix.det_mul]
    exact ((group G).det hx).mul hu
  obtain ⟨v,hv,ha⟩ := weightChoice ht hx'
  obtain ⟨b,rfl⟩ := hm.coordinates _ hv
  obtain ⟨a,hd,ρ,hρ⟩ := choose_dominant hm b h
  obtain ⟨Y,hY⟩ := ρ.property
  let y : M k n := Y.val
  have hy : y ∈ mats G := Y.property.1
  have hyr : Rel (grade w a) (grade w b) y := by
    rw [hρ]
    exact (WeylStep.moved_entries ρ Y hY ⟨grade w b,hm.grade_co b⟩).1
  have hyx := ((group G).group _ hy).2.2 _ hx
  refine ⟨a,hd,_,hyx,?_⟩
  rw [Matrix.mul_assoc]
  apply aligns_of_rel (rel_mul hyr (ha.eqs hx'))
  rw [Matrix.det_mul]
  exact ((group G).det hy).mul hx'

lemma dominant_incl (hm : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hd : Dominant D h b) : NegSub (mats G) (-grade w b) (-grade w h) := by
  intro y hy i j hn hl
  simp only [Pi.neg_apply,neg_lt_neg_iff] at hl ⊢
  obtain ⟨d,hd'⟩ := hm.root_of_entry hy (ne_of_apply_ne _ hl.ne') hn
  have he : 0 < pairing (w i - w j) b := by
    rw [pairing_sub]
    exact sub_pos.mpr hl
  have hh : pairing (w i - w j) h ≠ 0 := hr _ hd'
  have hh' : 0 < pairing (w i - w j) h := by
    by_contra! hle
    have hlt : 0 < pairing (-(w i - w j)) h := by
      change 0 < pairing _ _
      rw [RParIntegral100.Roots.pneg]
      exact neg_pos.mpr (lt_of_le_of_ne hle hh)
    have hh0 := hd _ (hm.neg_root hd') hlt
    change 0 ≤ pairing (-(w i - w j)) b at hh0
    rw [RParIntegral100.Roots.pneg] at hh0
    exact (not_lt_of_ge (neg_nonneg.mp hh0)) he
  rw [pairing_sub] at hh'
  exact sub_pos.mp hh'

lemma orbit_of_align (hm : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (t : kˣ) (ht : Function.Injective (fun z : ℤ => t ^ z))
    (hx : x ∈ mats G) (he : Aligns (grade w a) (grade w b) x) :
    ∃ σ : ModelW G, grade w a = grade w b ∘ WY.coord σ := by
  obtain ⟨u,hu,rfl⟩ := hx
  have ha : tor w (fun j => t ^ a j) =
      u.val * tor w (fun j => t ^ b j) * SatakeLeading.rot 1 u.inv := by
    rw [tor_pow,tor_pow,←he t,WC.ad,←Matrix.coe_units_inv]
    rfl
  obtain ⟨y,hy,hn,hy'⟩ := hm.twisted_normalizer h hr 1 (fun _ => rfl)
    (z := fun j => t ^ b j) (z' := fun j => t ^ a j) ⟨⟨u,hu⟩,ha⟩
  apply orbit_of_rel hm hy hn
  rw [tor_pow,tor_pow] at hy'
  have he' : pt (grade w a) t * y.val = y.val * pt (grade w b) t := by
    rw [hy']
    change y.val * pt (grade w b) t * y.inv * y.val = _
    rw [Matrix.mul_assoc,y.inv_val,Matrix.mul_one]
  intro i j hj
  have hij := congrArg (fun l : M k n => l i j) he'
  simp only [pt,Matrix.diagonal_mul,Matrix.mul_diagonal] at hij
  apply ht
  apply Units.ext
  exact mul_right_cancel₀ hj (hij.trans (mul_comm _ _))

lemma fixed_align (hm : model G w D)
    (hp : ∀ g : k ≃ₐ[F] k, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hf : RParIntegral100.Frame σ (mats G) (grade w h))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hd : Dominant D h b)
    (t : kˣ) (ht : Function.Injective (fun z : ℤ => t ^ z))
    (hc : Columns σ c) (hu : IsUnit c.det) (hx : x ∈ mats G)
    (he : Aligns (grade w b) e (x*c)) :
    ∀ g i, grade w b (σ g i) = grade w b i := by
  intro g
  obtain ⟨a,ha⟩ := permutation_grade hm (σ g) (hp g) b
  apply dominant_fixed hm hr hd (σ g) (hf.deg g) ha
  have hg : ga σ g x ∈ mats G := hf.stable g _ hx
  have hy : ga σ g x * x⁻¹ ∈ mats G :=
    ((group G).group _ hg).2.2 _ ((group G).group _ hx).2.1
  apply orbit_of_align hm hr t ht hy
  have hxc : IsUnit (x*c).det := by
    rw [Matrix.det_mul]
    exact ((group G).det hx).mul hu
  have hxc' : IsUnit ((x*c)⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hxc))
  have hrel : Rel (grade w a) e (ga σ g x*c) := by
    intro i j hij
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    rw [hc.act] at hij
    rw [ha,Function.comp_apply,Equiv.symm_apply_apply]
    exact he.eqs hxc i j ((map_ne_zero _).mp hij)
  have hr' := rel_mul hrel ((he.rev hxc).eqs hxc')
  rw [Matrix.mul_inv_rev, ←Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu] at hr'
  exact aligns_of_rel hr' ((group G).det hy)

end
end USieg
end

section
namespace USieg
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan RParIntegral100
noncomputable section
variable {n r : ℕ} {F k : Type} [Field F] [Field k] [Algebra F k]
    {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
    {v e : Fin n → ℤ} {x c : M k n} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {a b h : Lattice r}

theorem conj_one [Infinite F] [IsAlgClosed k] [Normal F k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hi : RParIntegral100.Roots.Integral G) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (k ≃ₐ[F] k)))
    (hp : ∀ g : k ≃ₐ[F] k, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hh : ∀ g i, grade w h (σ g i) = grade w h i)
    (t : kˣ) (ht : Function.Injective (fun z : ℤ => t ^ z))
    (hu : IsUnit c.det) (hs : RParIntegral100.sep F c) (hc : Columns σ c)
    (he : ∀ t : kˣ, WC.ad c (pt e t) ∈ mats G) :
    ∃ y ∈ G, rationalPt σ y.val ∧ ∃ b : Lattice r,
      (∀ g i, grade w b (σ g i) = grade w b i) ∧ Aligns (grade w b) e (y.val*c) := by
  have hf := make_frame hm hi ho hp hh
  obtain ⟨b,hd,z,hz,ha⟩ := dominant_align hm h hu he
  have hσ := fixed_align hm hp hf hr hd t ht hc hu hz ha
  obtain ⟨a,ha',ra,u,hu',hl,su,hua⟩ := RParIntegral100.chooseLower hf p
    (fun l => hi.map (iterateFrobenius k p l)) hm.irreducible hm.isClosed
    (hm.grade_co b) (dominant_incl hm hr hd) hz hu hs ha
  have ri := ra.inv ((group G).group _ ha').1
  have ru : rationalPt σ u := ⟨su,(hc.mul ri).lower_fixed hσ hl hua⟩
  have hx := ((group G).group _ hu').2.2 _ ((group G).group _ ha').2.1
  rw [←Matrix.mul_assoc] at hua
  obtain ⟨_,⟨y,hy,rfl⟩,ry,hey⟩ :=
    exact_align (group G) hm.isClosed (hm.grade_co b) hσ hc hu hs hz ha hx (ru.mul ri) hua
  exact ⟨y,hy,ry,b,hσ,hey⟩

/-- An alignment only uses the partition into equal weights. -/
theorem change_weight [Infinite k] (hm : model G w D)
    (hu : IsUnit c.det) (hc : Columns σ c)
    (he : ∀ t : kˣ, WC.ad c (pt e t) ∈ mats G)
    {y : (M k n)ˣ} (hy : y ∈ G) (ry : rationalPt σ y.val)
    (ha : Aligns (grade w b) v (y.val*c)) (hv : ∀ i j, v i = v j → e i = e j) :
    ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
      Aligns (grade w a) e (y.val*c) := by
  let m := y.val*c
  have hm' : IsUnit m.det := by
    rw [show m = _ from rfl,Matrix.det_mul]
    exact ((group G).det (mats_mem hy)).mul hu
  have hr (i) : ∃ j, m i j ≠ 0 := by
    by_contra! hn
    exact hm'.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hn)
  choose j hj using hr
  let d := fun i => e (j i)
  have hrel : Rel d e m := fun i l hl =>
    hv _ _ ((ha.eqs hm' _ _ (hj i)).symm.trans (ha.eqs hm' _ _ hl))
  have al := aligns_of_rel hrel hm'
  have hco : co (mats G) d := by
    intro s
    rw [←al s,show m = _ from rfl,WC.ad_mul]
    exact RParIntegral100.ad_mem (group G) (mats_mem hy) (he s)
  obtain ⟨a,hg⟩ := hm.coordinates _ hco
  refine ⟨a,?_,hg.symm ▸ al⟩
  intro g i
  rw [hg]
  apply hrel (σ g i) (j i)
  have eq : m (σ g i) (j i) = g (m i (j i)) := (hc.mul ry) g _ _
  rw [eq]
  exact (map_ne_zero _).mpr (hj i)

theorem parameter (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] :
    ∃ t : (AlgebraicClosure F)ˣ, Function.Injective (fun z : ℤ => t ^ z) := by
  let i := (algebraMap F (AlgebraicClosure F)).comp (algebraMap (RatFunc (ZMod p)) F)
  let t : (AlgebraicClosure F)ˣ := Units.mk0 (i RatFunc.X) ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  refine ⟨t,injective_zpow_iff_not_isOfFinOrder.mpr
    (injective_pow_iff_not_isOfFinOrder.mp ?_)⟩
  intro a b h
  have he : i RatFunc.X ^ a = i RatFunc.X ^ b := by
    simpa only [Units.val_pow_eq_pow_val,t,Units.val_mk0] using congrArg Units.val h
  rw [←map_pow,←map_pow] at he
  have he' := i.injective he
  have hp : (Polynomial.X : Polynomial (ZMod p)) ^ a = Polynomial.X ^ b :=
    IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)) (by
      simpa [RatFunc.algebraMap_X] using he')
  simpa using congrArg Polynomial.natDegree hp

/-- For a fixed descended frame, finitely many rational conjugators suffice for
all one-parameter subgroups obtained by assigning integer weights to its columns. -/
theorem conj_finite (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {G : Subgroup (M (AlgebraicClosure F) n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n)}
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set ((AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))))
    (hp : ∀ g : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F), ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hreg : ∃ h, (∀ g i, grade w h (σ g i) = grade w h i) ∧ ∀ d ∈ D, pairing d.1 h ≠ 0)
    (c : (M (AlgebraicClosure F) n)ˣ)
    (hs : ∀ i j, IsSeparable F (c.val i j)) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j)) :
    ∃ Y : Set (M (AlgebraicClosure F) n)ˣ, Y.Finite ∧ (∀ y ∈ Y, y ∈ G ∧ rationalPt σ y.val) ∧
      ∀ e : Fin n → ℤ, (∀ t : (AlgebraicClosure F)ˣ, WC.ad c.val (pt e t) ∈ mats G) →
      ∃ y ∈ Y, ∃ b : Lattice r, (∀ g i, grade w b (σ g i) = grade w b i) ∧
        Aligns (grade w b) e (y.val*c.val) := by
  classical
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : CharP (AlgebraicClosure F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (AlgebraicClosure F))
    p (Fact.out : p.Prime).ne_zero
  have hi : RParIntegral100.Roots.Integral G := ⟨S,hG⟩
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp c.isUnit
  have hs' : RParIntegral100.sep F c.val := fun i j => mem_separableClosure_iff.mpr (hs i j)
  obtain ⟨h,hh,hr⟩ := hreg
  obtain ⟨t,ht⟩ := parameter p F
  let f := fun e : Fin n → ℤ => fun i j => e i = e j
  let E := {e : Fin n → ℤ | ∀ t : (AlgebraicClosure F)ˣ, WC.ad c.val (pt e t) ∈ mats G}
  obtain ⟨W,hW,hfin,himg⟩ :=
    (Set.toFinite (f '' E)).exists_subset_finite_image_eq (Set.Subset.rfl)
  choose y hy ry ay using fun e : W =>
    conj_one p hi hm ho hp hr hh t ht hu hs' hc (hW e.property)
  have : Finite W := hfin.to_subtype
  refine ⟨Set.range y, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨e,rfl⟩
    exact ⟨hy e,ry e⟩
  intro e he
  have hi' : f e ∈ f '' W := by rw [himg]; exact ⟨e,he,rfl⟩
  obtain ⟨v,hv,ev⟩ := hi'
  let z : W := ⟨v,hv⟩
  obtain ⟨b,_,hb⟩ := ay z
  refine ⟨_,Set.mem_range_self z,change_weight hm hu hc he (hy z) (ry z) hb ?_⟩
  intro i j hij
  exact (congrFun (congrFun ev i) j).mp hij

end
end USieg
end

section
namespace USieg
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeData.Cartan RParIntegral100
open LiuWeyl.WN LiuWeyl.WY
variable {F : Type} [Field F] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {G : Subgroup (TMA.U (Fin n) (TMA.B F))}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)}

abbrev Ad (K : ∀ v, Subgroup ↥(H v)) :=
  RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite

def step (w : Fin n → Lattice r) (v₀ : Place F) (s : Fˣ) (a : Lattice r) (t : Ad K) : Prop :=
  (∀ v, v ≠ v₀ → t v = 1) ∧
    (t v₀).val.val = Matrix.diagonal (fun i => TMA.emb (V v₀) (s ^ (-(grade w a i))).val)

def Local (S : Set (MvPolynomial (Bi n) ℤ)) (σ : TMA.G F →* Equiv.Perm (Fin n))
    (V : Place F → ValuationSubring (TMA.B F))
    (H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))) : Prop :=
  ∀ v g, g ∈ H v ↔ ICv.good S g ∧ g.val ∈ closure
      {x | ∃ y, RadA.desc σ y ∧ ∀ i j, x i j = TMA.coeV (V v) (y i j)}

lemma grade_neg' (w : Fin n → Lattice r) (a : Lattice r) (i : Fin n) :
    grade w (-a) i = -grade w a i := by
  simp [SatakeData.grade,pairing,Finset.sum_neg_distrib]

theorem step_exists (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (hl : Local S σ V H) (K : ∀ v, Subgroup ↥(H v))
    (v₀ : Place F) (s : Fˣ) (a : Lattice r)
    (ha : ∀ g i, grade w a (σ g i) = grade w a i) :
    ∃ t : Ad K, step w v₀ s a t := by
  classical
  let f := algebraMap F (TMA.B F)
  obtain ⟨y,hy,ey⟩ := hm.grade_co (-a) (Units.map f.toMonoidHom s)
  have hd : RadA.desc σ y.val := by
    rw [ey]
    apply RadA.descTor
    intro g i
    rw [grade_neg',grade_neg',ha]
  let e := TMA.coeV (V v₀)
  have ht : ICv.mp e y ∈ H v₀ :=
    (hl v₀ _).mpr ⟨ICv.go e ((hg y).mp hy),subset_closure ⟨y.val,hd,fun _ _ => rfl⟩⟩
  let t : H v₀ := ⟨_,ht⟩
  refine ⟨RestrictedProduct.mulSingle K v₀ t,
    fun _ h => RestrictedProduct.mulSingle_eq_of_ne K t h,?_⟩
  rw [RestrictedProduct.mulSingle_eq_same]
  change e.mapMatrix y.val = _
  rw [ey]
  change e.mapMatrix (RadA.tor _ _) = _
  rw [RadA.torMap,RadA.tor]
  apply congrArg Matrix.diagonal
  funext i
  rw [grade_neg',←map_zpow,←map_zpow]
  rfl

/-- Vanishing of the root pairings gives both triangular inequalities on all points. -/
lemma central_high (hm : model G w D) (a : Lattice r)
    (ha : ∀ d ∈ D, pairing d.1 a = 0) {x} (hx : x ∈ mats G) :
    High (grade w a) 0 x := by
  refine transferHigh (group G) hm.irreducible hm.isClosed
    (hm.grade_co 0) (hm.grade_co a) ?_ hx ?_
  · intro t ht i j hn hij
    obtain ⟨b,hb⟩ := hm.root_of_entry ht (ne_of_apply_ne _ hij.ne) hn
    have he : pairing (w i - w j) a = 0 := ha _ hb
    rw [pairing_sub] at he
    exact (hij.ne (sub_eq_zero.mp he)).elim
  intro i j he
  simp [SatakeData.grade,pairing] at he

lemma central_block (hm : model G w D) (a : Lattice r)
    (ha : ∀ d ∈ D, pairing d.1 a = 0) {x} (hx : x ∈ mats G) :
    ∀ i j, grade w a i ≠ grade w a j → x i j = 0 := by
  intro i j hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact central_high hm a ha hx i j (sub_neg.mpr h)
  have ha' : ∀ d ∈ D, pairing d.1 (-a) = 0 := by
    intro d hd
    rw [pair_flip,RParIntegral100.Roots.pneg,pair_flip,ha d hd,neg_zero]
  apply central_high hm (-a) ha' hx i j
  rw [grade_neg',grade_neg']
  exact sub_neg.mpr (neg_lt_neg h)

lemma central_entries (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (a : Lattice r) (ha : ∀ d ∈ D, pairing d.1 a = 0)
    {E : Type} [Field E] (f : TMA.B F →+* E)
    {y : TMA.U (Fin n) E} (hy : ICv.good S y) :
    ∀ i j, grade w a i ≠ grade w a j → y.val i j = 0 := by
  let := f.toAlgebra
  intro i j hn
  have hz : LiuWeyl.WG.zero (mats G) (MvPolynomial.X (i,j)) := by
    intro x hx
    rw [MvPolynomial.eval_X]
    exact central_block hm a ha hx i j hn
  have he := point_of_good hg y hy _ hz
  rw [LiuWeyl.WG.ev,MvPolynomial.aeval_X] at he
  exact he

lemma step_center (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (hl : Local S σ V H) {v₀ : Place F} {s : Fˣ} {a : Lattice r}
    (ha : ∀ d ∈ D, pairing d.1 a = 0) {t : Ad K} (ht : step w v₀ s a t) :
    t ∈ Subgroup.center (Ad K) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply RestrictedProduct.ext
  intro v
  change y v * t v = t v * y v
  by_cases h : v = v₀
  · subst v
    apply Subtype.ext
    apply Units.ext
    change (y v₀).val.val * (t v₀).val.val = (t v₀).val.val * (y v₀).val.val
    rw [ht.2]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hij : grade w a i = grade w a j
    · rw [hij,mul_comm]
    have hy := ((hl v₀ _).mp (y v₀).property).1
    rw [central_entries hg hm a ha (TMA.coeV (V v₀)) hy i j hij,zero_mul,mul_zero]
  rw [ht.1 v h,mul_one,one_mul]

lemma step_prod {v₀ : Place F} {s : Fˣ} {a b : Lattice r} {z u t : Ad K}
    (hz : step w v₀ s (a-b) z) (hu : step w v₀ s b u) (ht : step w v₀ s a t) :
    z*u = t := by
  apply RestrictedProduct.ext
  intro v
  change z v * u v = t v
  by_cases h : v = v₀
  · subst v
    apply Subtype.ext
    apply Units.ext
    change (z v₀).val.val * (u v₀).val.val = (t v₀).val.val
    rw [hz.2,hu.2,ht.2,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [←map_mul,←Units.val_mul,←zpow_add,SatakeData.grade,pair_right_sub]
    change TMA.emb _ (s ^ (-(pairing (w i) a - pairing (w i) b) + -pairing (w i) b)).val =
      TMA.emb _ (s ^ (-pairing (w i) a)).val
    rw [show -(pairing (w i) a - pairing (w i) b) + -pairing (w i) b = -pairing (w i) a by omega]
  rw [hz.1 v h,hu.1 v h,ht.1 v h,mul_one]

/-- Retain one allowed weight for each root profile, and absorb the difference
into the adelic center. The compact set stays unchanged. -/
theorem shrink (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (hl : Local S σ V H) (K : ∀ v, Subgroup ↥(H v)) (Q : Subgroup (Ad K))
    (hcover : ∃ v₀ : Place F, ∃ s : Fˣ, (↑(s⁻¹) : F) ∉ v₀.val ∧
      ∃ C : Set (Ad K), IsCompact C ∧ ∀ x : Ad K,
        ∃ q ∈ Q, ∃ a : Lattice r, (∀ g i, grade w a (σ g i) = grade w a i) ∧
          ∃ t : Ad K, step w v₀ s a t ∧ ∃ y ∈ C, x = q*t*y) :
    ∃ v₀ : Place F, ∃ s : Fˣ, (↑(s⁻¹) : F) ∉ v₀.val ∧
      ∃ R : Set (Lattice r), (∀ a ∈ R, ∀ g i, grade w a (σ g i) = grade w a i) ∧
        Set.InjOn (fun a : Lattice r => fun d : ↥D => pairing d.val.1 a) R ∧
        ∃ C : Set (Ad K), IsCompact C ∧ ∀ x : Ad K,
          ∃ q ∈ Q, ∃ z : Subgroup.center (Ad K), ∃ a ∈ R, ∃ t : Ad K,
            step w v₀ s a t ∧ ∃ y ∈ C, x = q*z.val*t*y := by
  obtain ⟨v₀,s,hs,C,hC,hx⟩ := hcover
  let Z := {a : Lattice r | ∀ g i, grade w a (σ g i) = grade w a i}
  let f := fun (a : Lattice r) (d : ↥D) => pairing d.val.1 a
  obtain ⟨R,hR,hf⟩ := Set.exists_subset_bijOn Z f
  refine ⟨v₀,s,hs,R,fun _ h => hR h,hf.injOn,C,hC,?_⟩
  intro x
  obtain ⟨q,hq,a,ha,t,ht,y,hy,eq⟩ := hx x
  obtain ⟨b,hb,e⟩ := hf.surjOn (show f a ∈ f '' Z from ⟨a,ha,rfl⟩)
  have hfix : ∀ g i, grade w (a-b) (σ g i) = grade w (a-b) i := by
    intro g i
    have he (j) : grade w (a-b) j = grade w a j - grade w b j := pair_right_sub _ _ _
    rw [he,he,ha,hR hb g i]
  have hz : ∀ d ∈ D, pairing d.1 (a-b) = 0 := by
    intro d hd
    rw [pair_right_sub]
    exact sub_eq_zero.mpr (congrFun e ⟨d,hd⟩).symm
  obtain ⟨z,hz'⟩ := step_exists hg hm hl K v₀ s (a-b) hfix
  obtain ⟨u,hu⟩ := step_exists hg hm hl K v₀ s b (hR hb)
  refine ⟨q,hq,⟨z,step_center hg hm hl hz hz'⟩,b,hb,u,hu,y,hy,?_⟩
  change x = q*z*u*y
  rw [mul_assoc q z,step_prod hz' hu ht,eq]

end
end USieg
end
