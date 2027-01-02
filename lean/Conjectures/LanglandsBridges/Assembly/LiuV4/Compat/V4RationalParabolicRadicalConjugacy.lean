-- Adapted from the community proof Conjectures.LanglandsBridges.V4RationalParabolicRadicalConjugacy in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 9973457c81ad5175fb617fa685a7d012985c2426.
-- Import paths point to the compatible assembly copies.
import Mathlib
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.HighestWeight
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
namespace RPar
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

lemma Frame.fixedU (h : Frame σ G w) : GroupData (RPar.fixedU σ G w) where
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
    (x : M k n) (hx : x ∈ hull (RPar.fixedU σ G w)) :
    ad (pt w a) x ∈ hull (RPar.fixedU σ G w) := by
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
    (hx : x ∈ G) (dx : deep w 1 x) : x ∈ hull (RPar.fixedU σ G w) := by
  let S := hull (RPar.fixedU σ G w) ∩ G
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

lemma lowerHigh [Infinite k] {x : M k n} (hl : Lower w x)
    (hh : ∀ a : kˣ, High v 0 (ad x (pt w a))) : High v 0 x := by
  intro i j e
  let f := (x.map Polynomial.C * WN.curve w x⁻¹) i j
  have ef (t : k) : f.eval t = (x * WN.scaled w x⁻¹ t) i j := by
    have he : (x.map Polynomial.C * WN.curve w x⁻¹).map (Polynomial.evalRingHom t) =
        x * WN.scaled w x⁻¹ t := by
      rw [Matrix.map_mul,WN.curve_eval]
      have eq : (x.map Polynomial.C).map (Polynomial.evalRingHom t) = x := by ext; simp
      rw [eq]
    exact congrArg (fun u : M k n => u i j) he
  have eq : f = 0 := by
    refine f.eq_zero_of_infinite_isRoot ((Set.infinite_univ.sdiff
      (Set.finite_singleton (0 : k))).mono ?_)
    intro u hu
    let a := Units.mk0 u (show u ≠ 0 from hu.2)
    change f.eval ((algebraMap k k) (a:k)) = 0
    rw [ef, WN.scaled_base hl.inv]
    have ht (c : kˣ) : (pt w c).map (algebraMap k k) = pt w c := Matrix.map_id' _
    rw [ht,ht,← Matrix.mul_assoc,← Matrix.mul_assoc]
    have hd : High v 0 (pt w a) :=
      fun i j he => pt_diag _ _ _ _ (fun h => (sub_neg.mp he).ne (congrArg v h))
    exact ((hh a⁻¹).mul hd) i j e
  simpa only [eq,Polynomial.eval_zero, WN.scaled_zero hl.inv,Matrix.mul_one] using (ef 0).symm

lemma coHigh (w v : Fin n → ℤ) (a : kˣ) : High v 0 (pt w a) :=
  fun _ _ he => pt_diag _ _ _ _ (fun h => (sub_neg.mp he).ne (congrArg v h))

lemma ad_mem (h : GroupData G) {x y : M k n} (hx : x ∈ G) (hy : y ∈ G) :
    ad x y ∈ G := prodG h (prodG h hx hy) (h.group _ hx).2.1

def sameP (G : Set (M k n)) (w v : Fin n → ℤ) :=
  ∀ x ∈ G, High w 0 x ↔ High v 0 x

lemma compareLower [Infinite k] (h : GroupData G) (hw : co G w)
    {v' : Fin n → ℤ} {u u' : M k n} (hu : u ∈ G) (hu' : u' ∈ G)
    (hl : Lower w u) (hl' : Lower w u')
    (comp : ∀ x ∈ G, High v 0 (ad u x) ↔ High v' 0 (ad u' x)) :
    sameP G v v' ∧ High v' 0 (u' * u⁻¹) := by
  let z := u' * u⁻¹
  have hz : z ∈ G := prodG h hu' (h.group _ hu).2.1
  have rel (x) (hx : x ∈ G) : High v 0 x ↔ High v' 0 (ad z x) := by
    have e := comp _ (ad_mem h (h.group _ hu).2.1 hx)
    rw [ad_right (h.det hu),← ad_mul] at e
    exact e
  have hh : High v' 0 z :=
    lowerHigh (hl'.mul hl.inv) fun a => (rel _ (hw a)).mp (coHigh w v a)
  refine ⟨fun x hx => ?_,hh⟩
  rw [rel _ hx]
  exact ⟨fun ha => by
      have he : High v' 0 (ad z⁻¹ (ad z x)) := ha.conj (hh.inv (h.group _ hz).1)
        (h.group _ (h.group _ hz).2.1).1
      rwa [ad_left (h.det hz)] at he,
    fun ha => ha.conj hh (h.group _ hz).1⟩

lemma blockPreserve [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hv : co G v) (hp : sameP G v w) {y : M k n} (hy : lie G y)
    (hb : block v y) : High w 0 y := by
  intro i j hl
  apply lie_zero_coord (lie_levi h hi hc hv hy hb)
  intro x hx
  exact ((hp _ hx.1).mp (blk_high hx.2)) _ _ hl


end Lin

namespace Roots
open TcV
variable {k : Type} [Field k] {n r : ℕ} {D : Finset (TcV.X r × TcV.X r)}

lemma tzpm {A : Type} [CommGroup A] (a : A) (i j : ℤ) : a ^ (i*j) = (a ^ i) ^ j := zpow_mul a i j

def Shape (G : Subgroup (TcV.Mat n k)ˣ) (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r)) :=
    (∀ f h,TcV.van G (f*h) → TcV.van G f ∨ TcV.van G h) ∧
    (∀ g : (TcV.Mat n k)ˣ,(∀ f,TcV.van G f → MvPolynomial.eval (TcV.pt g.val g.inv) f=0) → g∈G) ∧
    (∀ N : Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥) ∧
    TcV.Span w ∧
    (∀ t : Fin r → kˣ, ∃ g∈G,g.val=TcV.T w t) ∧
    (∀ g∈G,(∀ t : Fin r → kˣ, Commute g.val (TcV.T w t)) → ∃ t,g.val=TcV.T w t) ∧
    (∀ a b : TcV.X r,(a,b) ∈ D ↔
      (a≠0 ∧ ∃ A,TcV.pin G w a A) ∧ TcV.pair a b = 2 ∧
        ∃ g∈G,∀ t : Fin r → kˣ,g.val * TcV.T w t * g.inv =
          TcV.T w (fun i=>t i / TcV.ev t a ^ b i))
variable {G : Subgroup (TcV.Mat n k)ˣ} {w : Fin n → TcV.X r}
lemma Shape.irr (h : Shape G w D) : WG.irred (pts G) := by
  intro f g hv
  have hh := (van_up _).mpr hv
  rw [map_mul] at hh
  exact (h.1 _ _ hh).imp (van_up _).mp (van_up _).mp

lemma Shape.closed (h : Shape G w D) : WG.closed (pts G) := by
  intro x hx hp
  refine ⟨hx.unit,h.2.1 _ ?_,rfl⟩
  intro f hf
  have he := vanPair hp hx f hf
  rw [pairEv,MvPolynomial.aeval_eq_eval,←hx.unit_spec,un_inv] at he
  exact he
lemma torus (h : Shape G w D) (x : TcV.Mat n k) (hx : WY.T (pts G) x) :
    ∃ t,x = TcV.T w t := by
  obtain ⟨⟨g,hg,rfl⟩,hd⟩ := hx
  apply h.2.2.2.2.2.1 g hg
  intro t
  rw [WY.diag_eq hd,TcV.T]
  change _ * _ = _ * _;simp only [Matrix.diagonal_mul_diagonal,mul_comm]
lemma maxt (h : Shape G w D) : WG.maxT (pts G) := by
  rintro _ ⟨g,hg,rfl⟩ hf
  obtain ⟨t,e⟩ := h.2.2.2.2.2.1 g hg (fun a => hf _ ⟨h.2.2.2.2.1 a,
    fun i j l => Matrix.diagonal_apply_ne _ l⟩)
  exact ⟨⟨g,hg,rfl⟩,by rw [e];exact fun i j l => Matrix.diagonal_apply_ne _ l⟩
lemma is_co (h : Shape G w D) (s : Fin r) :
    WY.co (pts G) (fun i => w i s) := by
  intro c
  let u (j : Fin r) := if j=s then c else 1
  have he : TcV.T w u = WY.pt (fun i => w i s) c := by
    simp [TcV.T,TcV.ev,u,WY.pt,ite_pow]
  rw [←he]
  exact h.2.2.2.2.1 u
lemma torparam (h : Shape G w D) : WG.torusParam (pts G) := by
  intro x hx
  obtain ⟨t,rfl⟩ := torus h x hx
  refine ⟨r,t,fun j i => w i j, is_co h,fun i => ?_⟩
  rw [TcV.T,Matrix.diagonal_apply_eq]
  exact map_prod (Units.coeHom k) (fun j => t j ^ w i j) Finset.univ
lemma red (h : Shape G w D) : WC.Reductive (pts G) := by
  intro N hN
  let M : Subgroup G :=
    { carrier := {x | x.val.val ∈ N}
      one_mem' := N.one_mem
      mul_mem' := fun {a b} ha hb => N.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change a.val.inv ∈ N
        rw [←un_inv]
        exact (hN _ ha).2.1 }
  have hn : M.Normal := by
    constructor
    intro x hx y
    change y.val.val * x.val.val * y.val.inv ∈ N
    rw [←un_inv]
    exact (hN _ hx).2.2.2 _ ⟨y.val,y.property,rfl⟩
  have he := h.2.2.1 M hn (fun x hx => (hN _ hx).2.2.1)
  intro x hx
  obtain ⟨g,hg,rfl⟩ := (hN _ hx).1
  have hmem : (⟨g,hg⟩:G) ∈ M := hx
  rw [he,Subgroup.mem_bot] at hmem
  exact congrArg (fun y : G => y.val.val) hmem

lemma recoverDeg {w : Fin n → TcV.X r} (h : TcV.Span w) [Infinite k] {z : Fin n → ℤ} (hc : WY.co (pts G) z)
    (hm : Shape G w D) : ∃ b : TcV.X r,∀ i, TcV.pair (w i) b = z i := by
  choose e he using fun j => h.sum (Pi.single j 1)
  let b : TcV.X r := fun j => ∑ i,z i * e j i
  refine ⟨b,fun i => WY.zpow_eq_ext (k:=k) fun c => ?_⟩
  obtain ⟨t,ht⟩ := torus hm _ ⟨hc c,WY.pt_diag _ _⟩
  have h1 (j) : TcV.ev t (w j) = c ^ z j := by
    apply Units.ext
    simpa only [TcV.T,WY.pt,Matrix.diagonal_apply_eq] using
      congrArg (fun y : TcV.Mat n k => y j j) ht.symm
  have h2 (j) : t j = c ^ b j := by
    rw [←ev_single t j,he,ev_each]
    simp only [h1,b,powers,←tzpm]
  apply congrArg Units.val
  rw [←h1]
  simp only [TcV.ev,h2,←tzpm,TcV.pair,powers]
  simp only [mul_comm]

lemma witness [IsAlgClosed k] (h : Shape G w D) {y : TcV.Mat n k}
    (hy : WG.lie (pts G) y) {i j} (hij : i ≠ j) (hne : y i j ≠ 0) :
    ∃ b, (w i - w j, b) ∈ D := by
  have hr := WG.rank_one_of_reductive (TcV.gd G) h.irr h.closed (red h) (torparam h) (maxt h)
  obtain ⟨x,hx,hp,hn⟩ := WY.onWeight_pick (TcV.gd G) hy hne
  obtain ⟨R⟩ := WY.rank_line (TcV.gd G) h.irr h.closed (torparam h) (maxt h) hr hx hp hij hn
  obtain ⟨v,hv,hd,ha⟩ := coroot R
  obtain ⟨b,hb⟩ := recoverDeg h.2.2.2.1 hv h
  let a := w i - w j
  have he : TcV.pair a b = 2 := by
    unfold a TcV.pair
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [←hd,←hb,←hb];rfl
  have hn' : a ≠ 0 := by
    intro e
    simp [e,TcV.pair] at he
  have hpin : TcV.pin G w a x := by
    refine ⟨fun e => hn (by rw [e];rfl),?_,pin_lie hx⟩
    intro r s hs
    funext m
    exact hp r s hs _ (is_co h m)
  refine ⟨b,?_⟩
  refine (h.2.2.2.2.2.2 a b).mpr ⟨⟨hn',_,hpin⟩,he,?_⟩
  obtain ⟨g,hg,eg⟩ := R.norm.1
  refine ⟨g⁻¹,G.inv_mem hg,fun t => ?_⟩
  change g.inv * TcV.T w t * g.val = _
  let s := fun m => t m / TcV.ev t a ^ b m
  have eq : TcV.T w t * g.val = g.val * TcV.T w s := by
    ext l m
    rw [TcV.T,TcV.T,Matrix.diagonal_mul,Matrix.mul_diagonal,eg]
    by_cases hz : R.z l m = 0
    · rw [hz,zero_mul,mul_zero]
    have hw : w m - w l = v m • a := by
      funext o
      rw [Pi.smul_apply,smul_eq_mul,mul_comm]
      exact ha l m hz _ (is_co h o)
    have hw' : TcV.ev s (w m) = TcV.ev t (w l) := by
      rw [show TcV.ev s (w m) = _ from div_weight t a b _,hb,←ev_mul,←hw,ev_sub,div_div_cancel]
    rw [hw',mul_comm]
  rw [mul_assoc,eq,←mul_assoc,g.inv_val,one_mul]


lemma pair_sub (x y z : X r) : pair (x-y) z = pair x z - pair y z := by
  simp only [TcV.pair,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma psub (x y z : X r) : pair x (y-z) = pair x y - pair x z := by
  rw [pair_comm,pair_sub,pair_comm y,pair_comm z]
lemma pmul (a : ℤ) (x y : X r) : pair x (a • y) = a * pair x y := by
  rw [pair_comm,pair_smul,pair_comm]
lemma pneg (x y : X r) : pair (-x) y = -pair x y := by
  rw [← neg_one_zsmul x,pair_smul,neg_one_mul]
def degree (w : Fin n → X r) (b : X r) : Fin n → ℤ := fun i => pair (w i) b

lemma degreeInj (hw : Span w) : Function.Injective (degree w) := by
  intro a b he
  apply hw.sep
  intro i
  rw [pair_comm,pair_comm b]
  exact congrFun he i

lemma eval_power (a : kˣ) (x y : X r) :
    TcV.ev (fun i => a ^ y i) x = a ^ pair x y := by
  simp only [TcV.ev,←tzpm,powers,TcV.pair,mul_comm]
lemma Tpow (w : Fin n → X r) (a : kˣ) (b : X r) :
    TcV.T w (fun i => a ^ b i) = WY.pt (degree w b) a := by
  simp only [TcV.T,eval_power,WY.pt,degree,Units.val_zpow_eq_zpow_val]
lemma Shape.co (h : Shape G w D) (b : X r) : WY.co (pts G) (degree w b) := by
  intro a
  rw [←Tpow]
  exact h.2.2.2.2.1 _

lemma pinLie {a : X r} {y} (ht : pin G w a y) : WG.lie (pts G) y := by
  intro f hf
  have he := ht.2.2 _ ((van_up _).mpr hf)
  rw [up,MvPolynomial.eval₂_rename] at he
  simpa only [Function.comp_def,TcV.pt,↓reduceIte,mul_comm Polynomial.X] using he

lemma pinEntry {a : X r} {y} (ht : pin G w a y) :
    ∃ i j, y i j ≠ 0 ∧ w i - w j = a := by
  by_contra! he
  apply ht.1
  ext i j
  exact by_contra fun hn => he i j hn (ht.2.1 i j hn)

def Reg (D : Finset (X r × X r)) (h : X r) : Prop := ∀ d ∈ D,pair d.1 h ≠ 0
def Dom (D : Finset (X r × X r)) (h b : X r) : Prop :=
  ∀ d ∈ D, 0 < pair d.1 h → 0 ≤ pair d.1 b
def Refl (D : Finset (X r × X r)) := ∀ d ∈ D,∀ e ∈ D,
  (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2) ∈ D
def Two (D : Finset (X r × X r)) := ∀ d ∈ D,pair d.1 d.2 = 2
variable {a b h t : X r}
lemma negative (hr : Refl D) (h2 : Two D) {d} (hd : d ∈ D) :
    (-d.1,-d.2) ∈ D := by
  have he := hr _ hd _ hd
  rw [h2 _ hd,two_zsmul,two_zsmul,sub_add_cancel_left,sub_add_cancel_left] at he
  exact he


variable {d : X r × X r}
def Refines (D : Finset (X r × X r)) (b t : X r) :=
  ∀ d ∈ D, pair d.1 b < 0 → pair d.1 t < 0

lemma Refines.pos (ht : Refines D b t) (hr : Refl D) (h2 : Two D)
    (hd : d ∈ D) (h : 0 < pair d.1 b) : 0 < pair d.1 t := by
  simpa only [pneg,neg_lt_zero] using ht _ (negative hr h2 hd)
    (show pair (-d.1) b < 0 by rwa [pneg,neg_lt_zero])

lemma Dom.refines (hb : Dom D h b) (hh : Reg D h) : Refines D b h := by
  intro d hd hn
  exact lt_of_not_ge fun hp => hn.not_ge (hb d hd (lt_of_le_of_ne hp (hh d hd).symm))

lemma rootBound [IsAlgClosed k] (H : Shape G w D)
    (hp : sameP (pts G) (degree w b) (degree w t)) (hd : d ∈ D)
    (hz : pair d.1 b = 0) : 0 ≤ pair d.1 t := by
  obtain ⟨⟨_,y,hy⟩,_⟩ := (H.2.2.2.2.2.2 d.1 d.2).mp hd
  have hb : block (degree w b) y := by
    intro i j hn
    by_contra he
    apply hn
    have e := hy.2.1 i j he
    rw [←e,pair_sub] at hz
    exact sub_eq_zero.mp hz
  have hi := blockPreserve (gd G) H.irr H.closed (H.co _) hp (pinLie hy) hb
  obtain ⟨i,j,hn,he⟩ := pinEntry hy
  rw [←he,pair_sub]
  exact le_of_not_gt fun hh => hn (hi i j hh)

lemma sameRef [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (hh : Reg D h) (hb : Dom D h b) (ht : Dom D h t)
    (hp : sameP (pts G) (degree w b) (degree w t)) : Refines D b t := by
  intro d hd hn
  have hl := hb.refines hh d hd hn
  have le : pair d.1 t ≤ 0 := by
    simpa only [pneg,neg_nonneg] using ht _ (negative hr h2 hd)
      (show 0 < pair (-d.1) h by rwa [pneg,neg_pos])
  apply lt_of_le_of_ne le
  intro he
  exact hn.not_ge (rootBound H (fun x hx => (hp x hx).symm) hd he)

lemma negIncl [IsAlgClosed k] (H : Shape G w D) (ht : Refines D b t) :
    NegSub (pts G) (degree w b) (degree w t) := by
  intro y hy i j hn hl
  obtain ⟨z,hz⟩ := witness H hy (ne_of_apply_ne _ hl.ne) hn
  have e := ht _ hz
  simp only [pair_sub,sub_neg] at e
  exact e hl
lemma posIncl [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (ht : Refines D b t) : NegSub (pts G) (-degree w b) (-degree w t) := by
  intro y hy i j hn hl
  simp only [Pi.neg_apply,neg_lt_neg_iff] at hl ⊢
  obtain ⟨z,hz⟩ := witness H hy (ne_of_apply_ne _ hl.ne') hn
  have e := ht.pos hr h2 hz
  simp only [pair_sub,sub_pos] at e
  exact e hl


def mir (d e : X r × X r) := (e.1 - pair e.1 d.2 • d.1, e.2 - pair d.1 e.2 • d.2)
lemma mir_inv (h : pair d.1 d.2 = 2) : Function.Involutive (mir d) := by
  intro e
  unfold mir
  simp only [pair_sub,pair_smul,psub,pmul,h]
  apply Prod.ext <;> dsimp <;> module

def score (D : Finset (X r × X r)) (h b : X r) := ∑ e ∈ D,pair e.1 b * pair e.1 h
lemma scorePos (hr : Refl D) (h2 : Two D) (hd : d ∈ D) (hp : 0 < pair d.1 h) :
    0 < score D h d.2 := by
  have hi := mir_inv (h2 d hd)
  have he : score D h d.2 = pair d.1 h * score D d.2 d.2 - score D h d.2 := by
    unfold score
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    symm
    refine Finset.sum_bij (fun e _ => mir d e) (hr _ hd)
      (fun _ _ _ _ hz => hi.injective hz) (fun e he => ⟨_,hr _ hd _ he,hi e⟩) ?_
    intro e he
    simp only [mir,pair_sub,pair_smul,h2 _ hd]
    ring
  have hl : 0 < score D d.2 d.2 := by
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    exact ⟨d,hd,by rw [h2 d hd]; decide⟩
  have := mul_pos hp hl
  omega

def refB (d : X r × X r) (b : X r) := b - pair d.1 b • d.2
lemma scoreInc (hr : Refl D) (h2 : Two D) (hd : d ∈ D) (hp : 0 < pair d.1 h)
    (hn : pair d.1 b < 0) : score D h b < score D h (refB d b) := by
  have e : score D h (refB d b) = score D h b - pair d.1 b * score D h d.2 := by
    simp only [score,refB,psub,pmul,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [e]
  have := mul_neg_of_neg_of_pos hn (scorePos hr h2 hd hp)
  omega

def possible (G : Subgroup (M k n)ˣ) (w : Fin n → X r) (e : Fin n → ℤ) (c : M k n) :=
  {b | ∃ y ∈ pts G,Aligns (degree w b) e (y*c)}
variable {e : Fin n → ℤ} {c : M k n}

lemma refPossible (H : Shape G w D) (hd : d ∈ D) (hb : b ∈ possible G w e c) :
    refB d b ∈ possible G w e c := by
  obtain ⟨y,hy,he⟩ := hb
  obtain ⟨_,_,g,hg,hn⟩ := (H.2.2.2.2.2.2 d.1 d.2).mp hd
  refine ⟨_,prodG (gd G) (show g.val ∈ pts G from ⟨g,hg,rfl⟩) hy,fun a => ?_⟩
  rw [Matrix.mul_assoc,ad_mul,he,←Tpow,←Tpow,ad,un_inv,hn,eval_power]
  congr 1
  funext i
  simp only [refB,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,←tzpm]
  exact (zpow_sub a _ _).symm


lemma possibleFin [Infinite k] (H : Shape G w D) (hc : IsUnit c.det) :
    (possible G w e c).Finite := by
  apply Set.Finite.of_finite_image _ (degreeInj H.2.2.2.1).injOn
  have hf : Set.Finite {u : Fin n → ℤ | ∀ i,u i ∈ Set.range e} :=
    Set.Finite.pi' (t:=fun _ => Set.range e) fun i => Set.finite_range _
  apply hf.subset
  rintro _ ⟨b,⟨y,hy,he⟩,rfl⟩ i
  have hu : IsUnit (y*c).det := by rw [det_mul];exact ((gd G).det hy).mul hc
  have ex : ∃ j, (y*c) i j ≠ 0 := by
    by_contra! hn
    exact hu.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hn)
  obtain ⟨j,hj⟩ := ex
  exact ⟨j,(he.eqs hu i j hj).symm⟩

lemma dominant [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (h : X r) (hc : IsUnit c.det) (he : ∀ a : kˣ, ad c (WY.pt e a) ∈ pts G) :
    ∃ b, Dom D h b ∧ b ∈ possible G w e c := by
  classical
  have hne : (possible G w e c).Nonempty := by
    obtain ⟨y,hy,ht⟩ := conjugateT (gd G) H.irr H.closed (torparam H) (maxt H) hc he
    have hu : IsUnit (y*c).det := by rw [det_mul];exact ((gd G).det hy).mul hc
    obtain ⟨v,hv,ha⟩ := weightChoice ht hu
    obtain ⟨b,hb⟩ := recoverDeg H.2.2.2.1 hv H
    exact ⟨b,y,hy,by rw [show degree w b = v from funext hb];exact ha⟩
  have hf := possibleFin (e:=e) H hc
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image hf.toFinset (score D h) (by simpa using hne)
  rw [Set.Finite.mem_toFinset] at hb
  refine ⟨b,?_,hb⟩
  intro d hd hp
  by_contra! hn
  exact (scoreInc hr h2 hd hp hn).not_ge (hm _ (hf.mem_toFinset.mpr (refPossible H hd hb)))


lemma regularLower [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (hh : Reg D h) (hb : Dom D h b) {u : M k n} (hu : u ∈ pts G)
    (hl : Lower (degree w b) u) : Lower (degree w h) u := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun ij : Fin n × Fin n =>
    degree w h ij.1 - degree w h ij.2)).bddAbove
  let s := max 0 m + 1
  let z := s • b + h
  have hs : 0 < s := by unfold s; omega
  have pe (x : X r) : pair x z = s * pair x b + pair x h := by
    rw [pair_comm]
    unfold z
    rw [pair_add,pair_smul,pair_comm b,pair_comm h]
  have lp : Lower (degree w z) u := by
    intro i j hij
    apply hl
    by_contra! hn
    have hhij : degree w h i - degree w h j ≤ m := hm ⟨(i,j),rfl⟩
    have hm' : s * degree w b i + s ≤ s * degree w b j := by
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left
        (show degree w b i + 1 ≤ degree w b j by omega) hs.le
    simp only [degree,pe] at hhij hm' hij
    unfold s at *
    omega
  have fh : Refines D h z := by
    intro d hd hn
    have le : pair d.1 b ≤ 0 := by
      simpa only [pneg,neg_nonneg] using hb _ (negative hr h2 hd)
        (show 0 < pair (-d.1) h by rwa [pneg,neg_pos])
    rw [pe]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs.le le) hn
  have fz : Dom D h z := by
    intro d hd hp
    rw [pe]
    exact add_nonneg (mul_nonneg hs.le (hb d hd hp)) hp.le
  exact high_lower (gd G) H.irr H.closed (H.co h) (H.co z)
    (negIncl H (fz.refines hh)) (posIncl H hr h2 fh) hu lp


def Integral (G : Subgroup (M k n)ˣ) := ∃ S : Set (MvPolynomial (TcV.Z n) ℤ),
    ∀ x,x ∈ G ↔ ∀ f ∈ S,MvPolynomial.eval₂ (Int.castRingHom k) (TcV.pt x.val x.inv) f = 0
lemma Integral.map (hi : Integral G) (φ : k →+* k) : ∀ x ∈ pts G, φ.mapMatrix x ∈ pts G := by
  obtain ⟨S,hs⟩ := hi
  rintro _ ⟨x,hx,rfl⟩
  let z := Units.map (φ.mapMatrix (m:=Fin n)).toMonoidHom x
  refine ⟨z,(hs z).mpr ?_,rfl⟩
  intro f hf
  have he := congrArg φ ((hs x).mp hx f hf)
  have hm : φ.comp (Int.castRingHom k) = Int.castRingHom k := by
    ext j
    simp
  have eq : φ ∘ TcV.pt x.val x.inv = TcV.pt z.val z.inv := by
    funext i
    simp only [TcV.pt,Function.comp_apply]
    split <;> rfl
  rwa [MvPolynomial.eval₂_comp_left,hm,eq,map_zero] at he

variable {F : Type} [Field F] [Algebra F k]
  {σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)}
  {α β : (k ≃ₐ[F] k) →* Autom r}

structure Acts (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (β : (k ≃ₐ[F] k) →* Autom r) (w : Fin n → X r)
    (D : Finset (X r × X r)) (h : X r) : Prop where
  deg : ∀ g b i, degree w (β g b) (σ g i) = degree w b i
  dom : ∀ b, Dom D h b → ∀ g, Dom D h (β g b)

lemma actions
    (hp : ∀ g,∀ x y : X r,pair (α g x) (β g y) = pair x y)
    (hd : ∀ g,∀ d ∈ D,(α g d.1,β g d.2) ∈ D)
    (hh : ∀ g,β g h = h)
    (hw : ∀ g i,w (σ g i) = α g (w i)) :
    Acts σ β w D h := by
  constructor
  · intro g b i
    rw [degree,hw,hp];rfl
  intro b hb g d hmem he
  have aux (z : X r) : pair ((α g⁻¹) d.1) z = pair d.1 (β g z) := by
    rw [←hp g,←LinearEquiv.mul_apply,←map_mul,mul_inv_cancel,map_one];rfl
  have hpos : 0 < pair (α g⁻¹ d.1) h := by rwa [aux,hh]
  rw [←aux]
  exact hb _ (hd _ _ hmem) hpos

lemma ga_idx (g : k ≃ₐ[F] k) (x : M k n) (i j) :
    ga σ g x (σ g i) (σ g j) = g (x i j) := by
  simp [ga_apply]
lemma buildFrame (H : Shape G w D) (hi : Integral G)
    (ha : Acts σ β w D h) (hh : ∀ g,β g h = h)
    (hop : IsOpen (α.ker : Set (k ≃ₐ[F] k))) (he : ∀ g,σ g = 1 ↔ α g = 1)
    (hp : ∀ g,∀ x ∈ G,∃ y ∈ G,∀ i j,y.val (σ g i) (σ g j) = x.val i j) :
    Frame σ (pts G) (degree w h) := by
  refine ⟨gd G,H.co _,fun g i => ?_,?_,?_⟩
  · simpa only [hh] using ha.deg g h i
  · intro g x hx
    obtain ⟨z,hz,eq⟩ := hi.map g.toRingEquiv.toRingHom x hx
    obtain ⟨y,hy,hy'⟩ := hp g z hz
    refine ⟨y,hy,?_⟩
    ext i j
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    obtain ⟨j,rfl⟩ := (σ g).surjective j
    rw [hy',eq,ga_idx];rfl
  · rwa [show (σ.ker : Set (k ≃ₐ[F] k)) = (α.ker : Set (k ≃ₐ[F] k)) from Set.ext he]


variable {u x q y : M k n}
lemma ga_ad (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (g : k ≃ₐ[F] k)
    (hx : IsUnit x) (y : M k n) : ga σ g (ad x y) = ad (ga σ g x) (ga σ g y) := by
  simp only [ad,map_mul,ga_inv g hx]

lemma Acts.high (ha : Acts σ β w D h) (g : k ≃ₐ[F] k) :
    High (degree w b) 0 x ↔ High (degree w (β g b)) 0 (ga σ g x) := by
  constructor
  · intro hh i j hij
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    obtain ⟨j,rfl⟩ := (σ g).surjective j
    rw [ha.deg,ha.deg] at hij
    rw [ga_idx,hh _ _ hij,map_zero]
  · intro hh i j hij
    have z := hh (σ g i) (σ g j) (by rwa [ha.deg,ha.deg])
    rwa [ga_idx,map_eq_zero] at z
lemma Acts.low (ha : Acts σ β w D h) (g : k ≃ₐ[F] k) (hl : Lower (degree w b) u) :
    Lower (degree w (β g b)) (ga σ g u) := by
  intro i j hij
  obtain ⟨i,rfl⟩ := (σ g).surjective i
  obtain ⟨j,rfl⟩ := (σ g).surjective j
  rw [ha.deg,ha.deg] at hij
  rw [ga_idx,hl _ _ hij,←ga_idx (σ:=σ) g 1,map_one]

lemma descent [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (hh : Reg D h) (hb : Dom D h b) (ha : Acts σ β w D h)
    (hf : Frame σ (pts G) (degree w h)) (hu : u ∈ pts G)
    (hl : Lower (degree w b) u) (g : k ≃ₐ[F] k)
    (hs : ∀ g,∀ x ∈ pts G,High (degree w b) 0 (ad u x) ↔
      High (degree w b) 0 (ad u (ga σ g x))) :
    ga σ g u = u ∧ Refines D b (β g b) ∧ Refines D (β g b) b := by
  have hx := hf.stable g _ hu
  have hw := regularLower H hr h2 hh hb hu hl
  have hd := ha.dom _ hb g
  have hl' := ha.low g hl
  have hw' := regularLower H hr h2 hh hd hx hl'
  have hc (x) (hxx : x ∈ pts G) : High (degree w b) 0 (ad u x) ↔
      High (degree w (β g b)) 0 (ad (ga σ g u) x) := by
    have he := (hs g⁻¹ x hxx).trans (ha.high g)
    rw [ga_ad _ _ ((gd G).group _ hu).1,←ga_mul,mul_inv_cancel,ga_one] at he
    exact he
  obtain ⟨hp,ht⟩ := compareLower (gd G) hf.co hu hx hw hw' hc
  have hst := sameRef H hr h2 hh hb hd hp
  have hts := sameRef H hr h2 hh hd hb (fun x hm => (hp x hm).symm)
  refine ⟨hl'.unique ?_ ht,hst,hts⟩
  exact high_lower (gd G) H.irr H.closed (H.co _) (H.co _)
    (negIncl H hst) (posIncl H hr h2 hts) hu hl


lemma orbitFin (hw : Span w) (ha : Acts σ β w D h) (b : X r) :
    (Set.range (fun g => β g b)).Finite := by
  apply Set.Finite.of_finite_image _ (degreeInj hw).injOn
  apply (Set.finite_range (fun z : Equiv.Perm (Fin n) => degree w b ∘ z)).subset
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  refine ⟨(σ g)⁻¹,?_⟩
  funext i
  obtain ⟨i,rfl⟩ := (σ g).surjective i
  simp [ha.deg]

lemma average (hw : Span w) (ha : Acts σ β w D h) (hb : Dom D h b)
    (he : ∀ g,Refines D b (β g b) ∧ Refines D (β g b) b) :
    ∃ t : X r,(∀ g,β g t = t) ∧ Dom D h t ∧ Refines D b t ∧ Refines D t b := by
  classical
  let S := (orbitFin hw ha b).toFinset
  have mem (z) : z ∈ S ↔ ∃ g, β g b = z := Set.Finite.mem_toFinset _
  have hn : S.Nonempty := ⟨_,(mem _).mpr ⟨1,rfl⟩⟩
  have cls (g : k ≃ₐ[F] k) (z) (hz : z ∈ S) : β g z ∈ S := by
    obtain ⟨t,rfl⟩ := (mem _).mp hz
    exact (mem _).mpr ⟨g*t,by rw [map_mul];rfl⟩
  let t := ∑ z ∈ S,z
  have ht (a : X r) : pair a t = ∑ z ∈ S,pair a z := by
    rw [pair_comm,←dual_app]
    unfold t
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => pair_comm z a
  refine ⟨t,?_,?_,?_,?_⟩
  · intro g
    unfold t
    rw [map_sum]
    refine Finset.sum_bij (fun z _ => β g z) (cls g)
      (fun _ _ _ _ e => (β g).injective e) ?_ (fun z _ => rfl)
    intro z hz
    exact ⟨_,cls g⁻¹ z hz,by rw [←LinearEquiv.mul_apply,←map_mul,mul_inv_cancel,map_one];rfl⟩
  · intro d hd hp
    rw [ht]
    apply Finset.sum_nonneg
    intro z hz
    obtain ⟨g,rfl⟩ := (mem _).mp hz
    exact ha.dom _ hb g d hd hp
  · intro d hd hn'
    rw [ht]
    apply Finset.sum_neg _ hn
    intro z hz
    obtain ⟨g,rfl⟩ := (mem _).mp hz
    exact (he g).1 d hd hn'
  · intro d hd hn'
    rw [ht] at hn'
    by_contra! hp
    apply hn'.not_ge
    apply Finset.sum_nonneg
    intro z hz
    obtain ⟨g,rfl⟩ := (mem _).mp hz
    exact le_of_not_gt fun hx => hp.not_gt ((he g).2 d hd hx)


lemma transferD [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (hst : Refines D b t) (hts : Refines D t b) (hx : x ∈ pts G) :
    deep (degree w b) 1 x → deep (degree w t) 1 x := by
  intro he
  have hl := high_lower (gd G) H.irr H.closed ((gd G).co_neg (H.co t)) ((gd G).co_neg (H.co b))
    (posIncl H hr h2 hst) (by simpa only [neg_neg] using negIncl H hts)
    hx (he.lo (by decide))
  simpa only [neg_neg] using deep_of_lower hl

lemma reinterpret [IsAlgClosed k] (H : Shape G w D) (hr : Refl D) (h2 : Two D)
    (hst : Refines D b t) (hts : Refines D t b) (hy : y ∈ pts G)
    (hc : IsUnit c.det) (he : Aligned (degree w b) e (y*c)) (hx : x ∈ pts G) :
    (High e 0 (ad c⁻¹ x) ↔ High (degree w t) 0 (ad y x)) ∧
    (deep e 1 (ad c⁻¹ x) ↔ deep (degree w t) 1 (ad y x)) := by
  have hh := he.eqv (x:=ad c⁻¹ x) 0
  have hu := he.eqvD (x:=ad c⁻¹ x)
  rw [ad_mul,ad_right hc] at hh hu
  have hz := ad_mem (gd G) hy hx
  exact ⟨hh.trans ⟨transferHigh (gd G) H.irr H.closed (H.co _) (H.co _) (negIncl H hts) hz,
                  transferHigh (gd G) H.irr H.closed (H.co _) (H.co _) (negIncl H hst) hz⟩,
         hu.trans ⟨transferD H hr h2 hst hts hz,transferD H hr h2 hts hst hz⟩⟩

lemma detectable [IsAlgClosed k] (H : Shape G w D) (hx : x ∈ pts G)
    (hn : ¬High (degree w t) 0 x) : ∃ d ∈ D,pair d.1 t ≠ 0 := by
  by_contra! he
  have h0 : Refines D t 0 := fun d hd hl => False.elim (hl.ne (he d hd))
  apply hn
  apply transferHigh (gd G) H.irr H.closed (H.co 0) (H.co t) (negIncl H h0) hx
  intro i j hij
  simp [degree,TcV.pair] at hij

def stableChart (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (G : Subgroup (M k n)ˣ)
    (e : Fin n → ℤ) (c : M k n) := ∀ g,∀ x ∈ pts G,
    High e 0 (ad c⁻¹ x) ↔ High e 0 (ad c⁻¹ (ga σ g x))

lemma relabel (hs : stableChart σ G e c) (hc : IsUnit c.det)
    (hq : q ∈ pts G) (ha : rationalPt σ q)
    (he : Aligned (degree w b) e (u * (q⁻¹*c))) :
    ∀ g,∀ x ∈ pts G,High (degree w b) 0 (ad u x) ↔
      High (degree w b) 0 (ad u (ga σ g x)) := by
  have e1 (x) : High e 0 (ad c⁻¹ (ad q x)) ↔ High (degree w b) 0 (ad u x) := by
    rw [he.eqv 0,ad_mul,ad_mul,ad_right hc,ad_left ((gd G).det hq)]
  intro g x hx
  have e2 := hs g _ (ad_mem (gd G) hq hx)
  rw [ga_ad σ g ((gd G).group _ hq).1,ha.2,e1,e1] at e2
  exact e2


lemma solve [Normal F k] [IsAlgClosed k] [Infinite F] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : Shape G w D) (hi : Integral G) (hr : Refl D) (h2 : Two D)
    (hh : Reg D h) (ha : Acts σ β w D h) (hf : Frame σ (pts G) (degree w h))
    (hc : IsUnit c.det) (hc' : sep F c) (he : ∀ a : kˣ, ad c (WY.pt e a) ∈ pts G)
    (hn : ∃ x ∈ pts G, ¬High e 0 (ad c⁻¹ x)) (hs : stableChart σ G e c) :
    ∃ y ∈ pts G, rationalPt σ y ∧ ∃ t : X r,
    (∀ g,β g t = t) ∧ (∀ g i,degree w t (σ g i) = degree w t i) ∧
    Dom D h t ∧ (∃ d ∈ D,pair d.1 t ≠ 0) ∧ ∀ x ∈ pts G,
    (High e 0 (ad c⁻¹ x) ↔ High (degree w t) 0 (ad y x)) ∧
    (deep e 1 (ad c⁻¹ x) ↔ deep (degree w t) 1 (ad y x)) := by
  obtain ⟨b,hb,z,hz,hz'⟩ := dominant H hr h2 h hc he
  have frob (l : ℕ) : ∀ x ∈ pts G, fr p l x ∈ pts G := hi.map _
  obtain ⟨a,haa,ra,u,hu,hu',su,hal⟩ := chooseLower hf p frob H.irr H.closed (H.co _)
    (posIncl H hr h2 (hb.refines hh)) hz hc hc' hz'
  have des (g) := descent H hr h2 hh hb ha hf hu hu' g (relabel hs hc haa ra hal)
  obtain ⟨t,ht,dom,hst,hts⟩ := average H.2.2.2.1 ha hb fun g => (des g).2
  have ru : rationalPt σ u := ⟨su,fun g => (des g).1⟩
  have hy := prodG (gd G) hu ((gd G).group _ haa).2.1
  have ry := ru.mul (ra.inv ((gd G).group _ haa).1)
  rw [←Matrix.mul_assoc] at hal
  have fin (x) (hx : x ∈ pts G) := reinterpret H hr h2 hst hts hy hc hal hx
  refine ⟨_,hy,ry,t,ht,fun g i => ?_,dom,?_,fin⟩
  · simpa only [ht] using ha.deg g t i
  obtain ⟨x,hx,hx'⟩ := hn
  exact detectable H (ad_mem (gd G) hy hx) fun hv => hx' ((fin x hx).1.mpr hv)

lemma chart_eq (c : (M k n)ˣ) (x : M k n) : ad c.val⁻¹ x = c.inv * x * c.val := by
  rw [ad,Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp c.isUnit),un_inv]
lemma high_iff (e : Fin n → ℤ) (x : M k n) :
    High e 0 x ↔ ∀ i j,e i < e j → x i j = 0 :=
  ⟨fun h i j hij => h i j (sub_neg.mpr hij),fun h i j hij => h i j (sub_neg.mp hij)⟩
lemma deep_iff (e : Fin n → ℤ) (x : M k n) :
    deep e 1 x ↔ ∀ i j,e i ≤ e j → x i j = (1 : M k n) i j :=
  ⟨fun h _ _ hij => h.entry (by omega),fun h => deep.of_entry (fun i j hij => h i j (by omega))⟩
lemma act_eq (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) (g : k ≃ₐ[F] k) (x : M k n) :
    ga σ g x = Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j)) := by
  ext i j
  exact ga_apply g x i j

end Roots
open Roots


end
end RPar
open RPar RPar.Roots

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4RationalParabolicRadicalConjugacy : (by
  classical
  exact
    ∀ (p:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) → IsOpen (α.ker:Set Γ) →
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i ≤ e j → x i j=(1:M B n) i j
    let act:=fun (g:Γ) (x:M B n)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    ∀ (c:(M B n)ˣ) (e:Fin n→ℤ),
    let chart:=fun x:M B n=>c.inv*x*c.val
    (∀ i j,IsSeparable F (c.val i j)) →
    (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
    (∃ x∈G,¬P e (chart x.val)) →
    (∀ g:Γ,∀ x∈G,P e (chart x.val) ↔ P e (chart (act g x.val))) →
    ∃ (y:(M B n)ˣ) (b:X),y∈G ∧
    (∀ i j,IsSeparable F (y.val i j)) ∧ (∀ g,act g y.val=y.val) ∧
    (∀ g,β g b=b) ∧ (∀ g i,deg b (σ g i)=deg b i) ∧
    (∀ d∈pos,0 ≤ pair d.1 b) ∧ (∃ d∈D,pair d.1 b≠0) ∧
    ∀ x∈G,(P e (chart x.val) ↔ P (deg b) (y.val*x.val*y.inv)) ∧
      (U e (chart x.val) ↔ U (deg b) (y.val*x.val*y.inv))) := by
  classical
  intro p hp F _ _ _ B Γ M Z coord pt r J X pair D h α β
  intro h2 _ hr _ hh hpair hd hfix _ ho ev T pin model pos simple
  intro n w G σ _ hm hint hw he hpmt _ deg P U act c e chart hc ht hn hs
  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  letI : CharP B p := CharP.of_ringHom_of_ne_zero (algebraMap F B) p hp.out.ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  letI : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have H : Shape G w D := hm
  have hi : Integral G := hint
  have ha : Acts σ β w D h := actions (α:=α) hpair hd hfix hw
  have hf := buildFrame H hi ha hfix (α:=α) ho he hpmt
  have hc' : IsUnit (Matrix.det c.val) := (Matrix.isUnit_iff_isUnit_det _).mp c.isUnit
  have htc (a : Bˣ) : LiuWeyl.WC.ad c.val (LiuWeyl.WY.pt e a) ∈ TcV.pts G := by
    simp only [LiuWeyl.WC.ad,TcV.un_inv,LiuWeyl.WY.pt,Units.val_zpow_eq_zpow_val]
    exact ht a
  have hn' : ∃ x ∈ TcV.pts G, ¬LiuWeyl.WN.High e 0 (LiuWeyl.WC.ad c.val⁻¹ x) := by
    obtain ⟨x,hx,hx'⟩ := hn
    refine ⟨x.val,⟨x,hx,rfl⟩,?_⟩
    rw [chart_eq,high_iff]
    exact hx'
  have hs' : stableChart σ G e c.val := by
    rintro g _ ⟨x,hx,rfl⟩
    rw [chart_eq,chart_eq,act_eq,high_iff,high_iff]
    exact hs g x hx
  obtain ⟨_,⟨y,hy,rfl⟩,ry,b,hb,hbi,hdom,hroot,fin⟩ :=
    RPar.Roots.solve p H hi hr h2 hh ha hf hc' hc htc hn' hs'
  refine ⟨y,b,hy,ry.1,?_,hb,hbi,?_,hroot,?_⟩
  · intro g
    unfold act
    rw [←act_eq σ g]
    exact ry.2 g
  · intro d hd
    exact hdom _ (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  intro x hx
  have res := fin x.val ⟨x,hx,rfl⟩
  simp only [chart_eq,high_iff,deep_iff] at res
  simp only [LiuWeyl.WC.ad,TcV.un_inv] at res
  exact res
