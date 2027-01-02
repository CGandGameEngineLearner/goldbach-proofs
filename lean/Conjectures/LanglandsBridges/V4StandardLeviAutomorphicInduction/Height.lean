import Mathlib
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.FlagDetection
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.SphericalSection

/-!
Use row minors to obtain a proper integer height on the rational flag space.
A central translation in the Levi isolates the first term. Construct the
normalizing character from block determinants and the product formula.
-/

section
/-!
A power of the relative modular character as a product of block determinants.

We use the Gram identity from SatakeData to find an integral coweight
whose pairing with the weight list is the sum of the roots outside the
Levi, up to a common positive factor. Weyl invariance makes this coweight
central on the Levi and descent preserves its degrees.
-/
namespace EisMod
noncomputable section
open SatakeLeading LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan
open scoped Classical
variable {n r : ℕ} {k : Type} [Field k]
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {G : Subgroup (M k n)ˣ} {c h : Lattice r}

variable [IsAlgClosed k]

def out (D : Finset (Lattice r × Lattice r)) (c : Lattice r) :=
  D.filter fun a => 0 < pairing a.1 c

def total (D : Finset (Lattice r × Lattice r)) (c e : Lattice r) :=
  ∑ a ∈ out D c, pairing a.1 e

theorem out_eq (hg : model G w D) (hr : ∀ a ∈ D, pairing a.1 h ≠ 0)
    (hd : ∀ a ∈ D, 0 < pairing a.1 h → 0 ≤ pairing a.1 c) :
    out D c = (D.filter fun a => 0 < pairing a.1 h) \
      ((D.filter fun a => pairing a.1 c = 0).filter fun a => 0 < pairing a.1 h) := by
  ext a
  simp only [out,Finset.mem_sdiff,Finset.mem_filter]
  by_cases ha : a ∈ D
  · have he := hr a ha
    have hf := hd a ha
    have hh := hd _ (hg.neg_root ha)
    simp only [pairing_left_neg] at hh
    simp only [ha,true_and]
    omega
  simp [ha]

theorem transport_total (hg : model G w D) (A : Lattice r → Lattice r)
    (hfix : ∀ d ∈ D, pairing d.1 (A c) = pairing d.1 c)
    (hp : ∀ d ∈ D, ∃ u : ↥D, ∀ e, pairing u.val.1 (A e) = pairing d.1 e)
    (z : Lattice r) :
    total D c (A z) = total D c z := by
  let I := out D c
  have h1 (d : ↥I) : ∃ u : ↥I, ∀ e, pairing u.val.1 (A e) = pairing d.val.1 e := by
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp d.property
    obtain ⟨u,hu⟩ := hp d.val hd
    have hn : 0 < pairing u.val.1 c := by rw [← hfix u.val u.property,hu]; exact hd'
    exact ⟨⟨u.val,Finset.mem_filter.mpr ⟨u.property,hn⟩⟩,hu⟩
  choose f hf using h1
  have h2 : Function.Injective f := by
    intro i j he
    let m (d : ↥I) : ↥D := ⟨d.val,(Finset.mem_filter.mp d.property).1⟩
    have e : m i = m j := hg.root_ext (by
      intro y
      change pairing i.val.1 y = pairing j.val.1 y
      rw [← hf i y,← hf j y,he])
    exact Subtype.ext (congrArg (fun t : ↥D => t.val) e)
  let s := Equiv.ofBijective f ⟨h2,Finite.surjective_of_injective h2⟩
  unfold total
  rw [← Finset.sum_attach,← Finset.sum_attach I (fun a => pairing a.1 z)]
  change (∑ i : ↥I, pairing i.val.1 (A z)) = ∑ i : ↥I, pairing i.val.1 z
  rw [← Equiv.sum_comp s (fun i : ↥I => pairing i.val.1 (A z))]
  exact Finset.sum_congr rfl fun i _ => hf i z

theorem total_wall (hg : model G w D) {a b : Lattice r} (hd : (a,b) ∈ D)
    (hc : pairing a c = 0) : total D c b = 0 := by
  obtain ⟨_,hp,_⟩ := (hg.2.2.2.2.2.2 a b).mp hd
  obtain ⟨ρ,hρ⟩ := hg.weyl_reflect hd
  obtain ⟨Y,hY⟩ := ρ.property
  obtain ⟨y,hy,ey⟩ := Y.property.1
  have hn : normal (mats G) y.val := ey.symm ▸ Y.property
  let A := fun e : Lattice r => e - pairing a e • b
  have hA (e : Lattice r) (i j : Fin n) (hij : y.val i j ≠ 0) :
      pairing (w i) (A e) = pairing (w j) e := by
    rw [ey] at hij
    have hw := hg.coord_entry Y ρ hY hij
    have hh : pairing (w (WY.coord ρ i)) e =
        pairing (w i) e - pairing (w i) b * pairing a e := hρ i e
    rw [hw] at hh
    rw [show A e = e - pairing a e • b from rfl,pair_right_sub,pair_right_smul,
      mul_comm (pairing a e)]
    exact hh.symm
  have he : A c = c := by simp [A,hc]
  have hb : A b = -b := by
    change b - pairing a b • b = -b
    rw [hp,show (2 : ℤ) • b = b+b by exact two_smul ℤ b]
    abel
  have hz := transport_total (c := c) hg A (fun _ _ => by rw [he])
    (fun d h => hg.transport_root hy (normal_torGroup hn) hA (a := d.1) (b := d.2) h) b
  rw [hb] at hz
  have hz' : total D c (-b) = - total D c b := by
    simp only [total,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  omega

theorem overlap (hg : model G w D) (s : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (s i) (s j) = x.val i j)
    (A : Lattice r → Lattice r) (hA : ∀ e i, grade w (A e) (s i) = grade w e i)
    (d : Lattice r × Lattice r) (hd : d ∈ D) :
    ∃ u : ↥D, ∀ e, pairing u.val.1 (A e) = pairing d.1 e := by
  obtain ⟨⟨hn,t,ht⟩,_⟩ := (hg.2.2.2.2.2.2 d.1 d.2).mp hd
  have he : ∃ i j, t i j ≠ 0 := by
    by_contra! h
    exact ht.1 (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := he
  have hp : ∀ x ∈ G, ∃ y ∈ G, y.val = rot s.symm x.val := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hs x hx
    refine ⟨y,hy,Matrix.ext fun l m => ?_⟩
    obtain ⟨l,rfl⟩ := s.surjective l
    obtain ⟨m,rfl⟩ := s.surjective m
    simp [rot,hy']
  have hne : i ≠ j := by
    rintro rfl
    exact hn (by rw [← ht.2.1 i i hij,sub_self])
  obtain ⟨a,ha⟩ := hg.root_of_entry (pin_rot_lie s.symm hp ht) (s.injective.ne hne)
    (by simpa only [rot,Matrix.of_apply,Equiv.symm_apply_apply] using hij)
  refine ⟨⟨_,ha⟩,fun e => ?_⟩
  change pairing (w (s i) - w (s j)) (A e) = _
  rw [← ht.2.1 i j hij,pairing_sub,pairing_sub]
  exact congrArg₂ (·-·) (hA e i) (hA e j)

theorem gram_sum (hg : model G w D) (s : Finset (Lattice r × Lattice r)) (hs : s ⊆ D) :
    ∃ N : ℤ, 0 < N ∧ ∃ z : Lattice r, ∀ e : Lattice r,
      (∑ i, pairing (w i) e * pairing (w i) z) =
        N * ∑ a ∈ s, pairing a.1 e := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,one_pos,0,fun e => by simp [pairing]⟩
  | @insert a s ha ih =>
    obtain ⟨hd,hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨N,hN,z,hz⟩ := ih hs'
    let m := ∑ i, pairing (w i) a.2 ^ 2
    have hm : 0 < m := hg.gram_square_pos hd
    refine ⟨N*m,mul_pos hN hm,(2*N) • a.2 + m • z,fun e => ?_⟩
    have hi : 2 * (∑ i, pairing (w i) e * pairing (w i) a.2) =
        m * pairing a.1 e := by rw [← pairing_dualHeight]; exact hg.gram_identity e hd
    have he (i : Fin n) :
        pairing (w i) e * pairing (w i) ((2*N) • a.2 + m • z) =
        2 * N * (pairing (w i) e * pairing (w i) a.2) +
        m * (pairing (w i) e * pairing (w i) z) := by
      rw [pair_right_add,pair_right_smul,pair_right_smul]; ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_insert ha,hz]
    linear_combination N * hi

theorem grade_central (hg : model G w D) {N : ℤ} {z : Lattice r}
    (hz : ∀ e, (∑ i, pairing (w i) e * pairing (w i) z) = N * total D c e)
    (a : Lattice r × Lattice r) (ha : a ∈ D) (hc : pairing a.1 c = 0) :
    pairing a.1 z = 0 := by
  have h1 := hz a.2
  rw [total_wall hg ha hc,mul_zero] at h1
  have h2 := hg.gram_identity z ha
  rw [pairing_dualHeight] at h2
  have h3 : (∑ i, pairing (w i) z * pairing (w i) a.2) = 0 :=
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h1
  rw [h3,mul_zero] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left (hg.gram_square_pos ha).ne'

theorem grade_fixed (hg : model G w D) {N : ℤ} {z : Lattice r}
    (hz : ∀ e, (∑ i, pairing (w i) e * pairing (w i) z) = N * total D c e)
    (s : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (s i) (s j) = x.val i j)
    (hc : ∀ i, grade w c (s i) = grade w c i) : ∀ i, grade w z (s i) = grade w z i := by
  choose A ha using permutation_grade hg s hs
  have hA (e : Lattice r) (i) : grade w (A e) (s i) = grade w e i := by simp [ha]
  have he : A c = c := hg.pair_ext fun i => by
    obtain ⟨i,rfl⟩ := s.surjective i
    exact (hA c i).trans (hc i).symm
  have ht := transport_total hg A (c := c) (fun d _ => by rw [he])
    (overlap hg s hs A hA) z
  have h₁ : (∑ i, grade w (A z) i * grade w z i) = ∑ i, grade w z i * grade w z i := by
    unfold SatakeData.grade
    rw [hz,hz,ht]
  have h₂ : (∑ i, grade w (A z) i ^ 2) = ∑ i, grade w z i ^ 2 := by
    rw [← Equiv.sum_comp s (fun i => grade w (A z) i ^ 2)]
    simp only [hA]
  have h₃ : (∑ i, (grade w (A z) i - grade w z i)^2) = 0 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_assoc,← Finset.mul_sum,h₁,h₂]
    simp only [sq]
    ring
  intro i
  have h₄ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h₃ (s i)
    (Finset.mem_univ _)
  rw [hA] at h₄
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h₄)).symm

end
end EisMod
end

section
namespace EisMod
noncomputable section
open SatakeData SatakeData.Cartan SatakeLeading ResearchSupport.Defs.Ramanujan
open LiuWeyl.WY
open scoped Classical
variable {n r : ℕ} {F E B : Type} [Field F] [Field E] [Field B]
variable {σ : TMA.G F →* Equiv.Perm (Fin n)}

def pad (u : Fin n → ℤ) (a : ℤ) (x : M E n) : M E n :=
  Matrix.of fun i j => if u i = a then x i j else (1 : M E n) i j

def bd (u : Fin n → ℤ) (a : ℤ) (x : M E n) := (pad u a x).det

variable (u : Fin n → ℤ) (a : ℤ)

theorem bd_one : bd u a (1 : M E n) = 1 := by
  have he : pad u a (1 : M E n) = 1 := by ext; simp [pad]
  rw [bd,he,Matrix.det_one]

theorem bd_mul {x y : M E n} (hx : ∀ i j, u i ≠ u j → x i j = 0) :
    bd u a (x*y) = bd u a x * bd u a y := by
  unfold bd
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  by_cases hi : u i = a
  · simp only [Matrix.mul_apply,pad,Matrix.of_apply,hi,ite_true]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : u t = a
    · simp [ht]
    rw [hx i t (by rw [hi];exact Ne.symm ht),zero_mul,zero_mul]
  have hi' (t : Fin n) : pad u a x i t = (1 : M E n) i t := by simp [pad,hi]
  rw [Matrix.mul_apply,show pad u a (x*y) i j = (1 : M E n) i j by simp [pad,hi]]
  simp_rw [hi']
  rw [← Matrix.mul_apply,Matrix.one_mul]
  simp [pad,hi]

theorem bd_map (f : E →+* B) (x : M E n) :
    f (bd u a x) = bd u a (x.map f) := by
  rw [bd,bd,f.map_det]
  congr 1
  ext
  simp [pad,Matrix.one_apply,apply_ite f]

theorem bd_perm (x : M E n) (s : Equiv.Perm (Fin n)) (hs : ∀ i, u (s i) = u i) :
    bd u a (x.submatrix s s) = bd u a x := by
  unfold bd
  rw [← Matrix.det_submatrix_equiv_self s (pad u a x)]
  congr 1
  ext
  simp [pad,Matrix.one_apply,hs]

theorem bd_cont [TopologicalSpace E] [IsTopologicalRing E] :
    Continuous (bd u a : M E n → E) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous fun x : M E n => if u i = a then x i j else (1 : M E n) i j
  split
  · exact (continuous_apply _).comp (continuous_apply _)
  exact continuous_const

theorem bd_ring (O : Subring E) (x : M E n) (hx : ∀ i j, x i j ∈ O) : bd u a x ∈ O := by
  let y : Matrix (Fin n) (Fin n) O := Matrix.of fun i j =>
    ⟨pad u a x i j, by
      simp only [pad,Matrix.of_apply,Matrix.one_apply]
      split
      · exact hx _ _
      split <;> simp⟩
  have h : O.subtype y.det = bd u a x := by
    rw [O.subtype.map_det]
    rfl
  exact h ▸ y.det.property

theorem bd_rational (hs : ∀ g i, u (σ g i) = u i)
    {x : M (TMA.B F) n} (hx : RadA.desc σ x) :
    ∃ b : F, algebraMap F (TMA.B F) b = bd u a x := by
  apply TMA.rational
  · apply mem_separableClosure_iff.mp
    exact bd_ring u a (separableClosure F (TMA.B F)).toSubalgebra.toSubring x
      (fun i j => mem_separableClosure_iff.mpr (hx.1 i j))
  intro g
  have eq : x.map g.toRingEquiv.toRingHom = x.submatrix (σ g) (σ g) :=
    Matrix.ext fun i j => (hx.2 g i j).symm
  change g.toRingEquiv.toRingHom (bd u a x) = _
  rw [bd_map,eq,bd_perm _ _ _ _ (hs g)]

theorem bd_closure (hs : ∀ g i, u (σ g i) = u i)
    {V : ValuationSubring (TMA.B F)} {x : M (TMA.E V) n}
    (hx : x ∈ closure {x | ∃ y, RadA.desc σ y ∧ ∀ i j, x i j = TMA.coeV V (y i j)}) :
    bd u a x ∈ closure (Set.range (TMA.emb V)) := by
  apply map_mem_closure (bd_cont u a) hx
  rintro z ⟨y,hy,hz⟩
  obtain ⟨b,hb⟩ := bd_rational u a hs hy
  refine ⟨b,?_⟩
  change TMA.coeV V (algebraMap F (TMA.B F) b) = _
  rw [hb,bd_map,show z = y.map (TMA.coeV V) from Matrix.ext hz]

lemma det_by_grade (m : Fin n → ℤ) (x : M E n)
    (hx : ∀ i j, m i ≤ m j → i ≠ j → x i j = 0) :
    x.det = ∏ i, x i i := by
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro s _ hne
    have hh : ∃ i, m (s i) ≤ m i ∧ s i ≠ i := by
      by_contra! h
      have h₀ (i : Fin n) : -m (s i) ≤ -m i := by
        by_cases hi : m (s i) ≤ m i
        · rw [h i hi]
        omega
      apply hne
      exact Equiv.ext fun i => h i (le_of_eq (neg_injective
        (perm_nonincreasing s (fun j => -m j) h₀ i)))
    obtain ⟨i,hi,hj⟩ := hh
    rw [Finset.prod_eq_zero (f := fun j => x (s j) j) (Finset.mem_univ i) (hx _ _ hi hj),smul_zero]
  simp

theorem zpow_sum_field {t : E} (ht : t ≠ 0) {I : Type} (s : Finset I) (e : I → ℤ) :
    t ^ (∑ i ∈ s, e i) = ∏ i ∈ s, t ^ e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,zpow_add₀ ht,ih,Finset.prod_insert hi]

theorem bd_upper {w : Fin n → Lattice r} {h e : Lattice r} {t : E} (ht : t ≠ 0)
    {H : Subgroup (M E n)ˣ} {b : H} (hb : SatakeSection.Upper t w h b e) :
    bd u a b.val.val = t ^ (∑ i, if u i = a then grade w e i else 0) := by
  rw [bd,det_by_grade (grade w h)]
  · rw [zpow_sum_field ht]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : u i = a <;> simp [pad,hi,hb i i le_rfl]
    rfl
  intro i j hij hne
  simp [pad,hb i j hij,Matrix.one_apply,hne]

end
end EisMod
end

section
namespace EisMod
noncomputable section
open SatakeData ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle EisFlag
open scoped Classical
variable {n r : ℕ} {F : Type} [Field F] {v : Place F} {V : ValuationSubring (TMA.B F)}
variable (k : Type) [Field k] [Finite k] [Algebra k F]
variable (hv : V.comap (algebraMap F (TMA.B F)) = v.val)

def valu (hv : V.comap (algebraMap F (TMA.B F)) = v.val) (x : TMA.E V) : ℤ :=
  vo k v (Function.invFun (SieD.inc v V hv) x)

lemma valu_inc (x : LocalField v) :
    valu k hv (SieD.inc v V hv x) = vo k v x := by
  rw [valu,Function.leftInverse_invFun (SieD.inc v V hv).injective x]

lemma valu_emb (x : F) :
    valu k hv (TMA.emb V x) = (Order.curve v k).ord x := by
  rw [← SieD.inc_at v V hv,valu_inc,vo_emb]

lemma valu_one : valu k hv 1 = 0 := by
  rw [← map_one (SieD.inc v V hv),valu_inc,vo_one]

lemma inc_base (x : LocalField v) :
    SieD.inc v V hv x ∈ closure (Set.range (TMA.emb V)) := by
  apply map_mem_closure (SieD.inc_cont v V hv) (SieD.dense_local v x)
  rintro y ⟨z,rfl⟩
  exact ⟨z,(SieD.inc_at v V hv z).symm⟩

lemma inc_inv_iff {x : LocalField v} (hx : x ≠ 0) :
    (SieD.inc v V hv x)⁻¹ ∈ TMA.O V ↔ vo k v x ≤ 0 := by
  rw [← map_inv₀,SieD.inc_int,← vo_nonneg k (inv_ne_zero hx)]
  have h := vo_mul k hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,vo_one] at h
  omega

variable (cmp : IsCompact (LocalIntegers v : Set (LocalField v)))

include cmp in
lemma valu_mul {x y : TMA.E V} (hx : x ∈ closure (Set.range (TMA.emb V)))
    (hy : y ∈ closure (Set.range (TMA.emb V))) (hn : x ≠ 0) (hm : y ≠ 0) :
    valu k hv (x*y) = valu k hv x + valu k hv y := by
  obtain ⟨a,rfl⟩ := SieD.inc_range v V hv cmp x hx
  obtain ⟨b,rfl⟩ := SieD.inc_range v V hv cmp y hy
  rw [← map_mul,valu_inc,valu_inc,valu_inc]
  exact vo_mul k ((map_ne_zero _).mp hn) ((map_ne_zero _).mp hm)

include cmp in
lemma valu_nonneg {x : TMA.E V} (hx : x ∈ closure (Set.range (TMA.emb V)))
    (hn : x ≠ 0) (hi : x ∈ TMA.O V) : 0 ≤ valu k hv x := by
  obtain ⟨a,rfl⟩ := SieD.inc_range v V hv cmp x hx
  rw [valu_inc,vo_nonneg k ((map_ne_zero _).mp hn)]
  exact (SieD.inc_int v V hv a).mp hi

include cmp in
theorem valu_uniform {t : TMA.E V} (ht : EisSat.unif V t) (m : ℤ) :
    valu k hv (t ^ m) = m := by
  obtain ⟨x,rfl⟩ := SieD.inc_range v V hv cmp t ht.1
  have hn := (map_ne_zero _).mp ht.2.1
  have hh := (ht.2.2 _ ht.1).mpr ⟨1,by exact subset_closure ⟨1,map_one _⟩,one_mem _,(mul_one _).symm⟩
  have hpos : 0 < vo k v x :=
    lt_of_not_ge (mt (inc_inv_iff k hv hn).mpr (hh.2.resolve_left ht.2.1))
  obtain ⟨z,hz⟩ := Order.order_surjective v k (Multiplicative.ofAdd 1)
  have h1 : vo k v z.val = 1 := by rw [vo_unit,hz]; rfl
  have he : SieD.inc v V hv z.val ∈ TMA.O V := by
    rw [SieD.inc_int,← vo_nonneg k z.ne_zero,h1]; decide
  have hi : (SieD.inc v V hv z.val)⁻¹ ∉ TMA.O V := by
    rw [inc_inv_iff k hv z.ne_zero,h1]; decide
  obtain ⟨y,hy,hiy,ey⟩ := (ht.2.2 _ (inc_base hv z.val)).mp ⟨he,.inr hi⟩
  have hy' : y ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero] at ey
    exact ((map_ne_zero _).mpr z.ne_zero) ey
  have h2 := valu_mul k hv cmp ht.1 hy ht.2.1 hy'
  rw [← ey,valu_inc,h1,valu_inc] at h2
  have h3 := valu_nonneg k hv cmp hy hy' hiy
  have hvx : vo k v x = 1 := by omega
  rw [← map_zpow₀,valu_inc]
  let a := Units.mk0 x hn
  rw [show x ^ m = (a ^ m).val by rw [Units.val_zpow_eq_zpow_val];rfl,
    vo_zpow,show a.val = x from rfl,hvx,mul_one]

end
end EisMod
end

section
namespace EisMod
noncomputable section
open SatakeData ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle EisFlag EisSat USieg
open scoped Classical
variable {n r : ℕ} {F : Type} [Field F]
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {u : Fin n → ℤ}

structure Stable (σ : TMA.G F →* Equiv.Perm (Fin n))
    (u : Fin n → ℤ) (K : ∀ v, Subgroup ↥(H v)) : Prop where
  fixed : ∀ g i, u (σ g i) = u i
  diag : ∀ v (x : H v) i j, u i ≠ u j → x.val.val i j = 0
  loc : ∀ v (x : H v), x.val.val ∈ closure
      {z | ∃ y, RadA.desc σ y ∧ ∀ i j, z i j = TMA.coeV (V v) (y i j)}
  integral : ∀ v, Integral (K v) (TMA.O (V v))
  cmp : ∀ v : Place F, IsCompact (LocalIntegers v : Set (LocalField v))

variable (k : Type) [Field k] [Finite k] [Algebra k F]
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hs : Stable σ u K)

def amount (u : Fin n → ℤ) (a : ℤ) (v : Place F) (x : H v) :=
  valu k (hv v) (bd u a x.val.val) * (Order.curve v k).deg

include hs

lemma bd_ne (a : ℤ) (v : Place F) (x : H v) : bd u a x.val.val ≠ 0 := by
  have he := bd_mul u a (y := (x⁻¹).val.val) (hs.diag v x)
  rw [← Units.val_mul,← Subgroup.coe_mul,mul_inv_cancel,Subgroup.coe_one,Units.val_one,bd_one] at he
  exact left_ne_zero_of_mul (he.symm.trans_ne one_ne_zero)

lemma amt_mul (a : ℤ) (v : Place F) (x y : H v) :
    amount k hv u a v (x*y) = amount k hv u a v x + amount k hv u a v y := by
  unfold amount
  rw [Subgroup.coe_mul,Units.val_mul,bd_mul u a (hs.diag v x),
    valu_mul k (hv v) (hs.cmp v) (bd_closure _ _ hs.fixed (hs.loc v x))
      (bd_closure _ _ hs.fixed (hs.loc v y)) (bd_ne hs a v x) (bd_ne hs a v y),add_mul]

lemma amt_nonneg (a : ℤ) (v : Place F) (x : H v) (hx : x ∈ K v) :
    0 ≤ amount k hv u a v x := by
  refine mul_nonneg (valu_nonneg k (hv v) (hs.cmp v) (bd_closure _ _ hs.fixed (hs.loc v x))
    (bd_ne hs a v x) ?_) (Int.natCast_nonneg _)
  exact bd_ring u a (TMA.O (V v)).toSubring x.val.val (fun i j => ((hs.integral v x).mp hx i j).1)

lemma amt_zero (a : ℤ) (v : Place F) (x : H v) (hx : x ∈ K v) :
    amount k hv u a v x = 0 := by
  have h₁ := amt_nonneg k hv hs a v x hx
  have h₂ := amt_nonneg k hv hs a v x⁻¹ ((K v).inv_mem hx)
  have he := amt_mul k hv hs a v x x⁻¹
  rw [mul_inv_cancel] at he
  have h0 : amount k hv u a v (1 : H v) = 0 := by
    rw [amount,Subgroup.coe_one,Units.val_one,bd_one,valu_one,zero_mul]
  omega

lemma amt_support (a : ℤ) (x : Ad K) :
    Function.HasFiniteSupport (fun v => amount k hv u a v (x v)) := by
  apply (Filter.eventually_cofinite (p := fun v => amount k hv u a v (x v) = 0)).mp
  exact x.2.mono fun v hx => amt_zero k hv hs a v (x v) hx

lemma amt_rat [AlgebraicCurve.IsCurveOver k F] (a : ℤ) {x : Ad K}
    (hx : rationalAd σ x) (v₀ : Place F) :
    (∑ᶠ v, amount k hv u a v (x v)) = 0 := by
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨b,hb⟩ := bd_rational u a hs.fixed hz
  have eh (v) : TMA.emb (V v) b = bd u a (x v).val.val := by
    change TMA.coeV (V v) (algebraMap _ _ b) = _
    rw [hb,bd_map,show (x v).val.val = z.map (TMA.coeV (V v)) from Matrix.ext (he v)]
  have hne : b ≠ 0 := by
    intro hb'
    apply bd_ne hs a v₀ (x v₀)
    rw [← eh,hb',map_zero]
  rw [← prod_formula k b hne]
  exact finsum_congr fun v => by rw [amount,← eh,valu_emb]

lemma amt_single (a : ℤ) (v : Place F) (x : H v) :
    (∑ᶠ w, amount k hv u a w (RestrictedProduct.mulSingle K v x w)) = amount k hv u a v x := by
  rw [finsum_eq_single _ v,RestrictedProduct.mulSingle_eq_same]
  intro w hw
  rw [RestrictedProduct.mulSingle_eq_of_ne K _ hw]
  exact amt_zero k hv hs a w 1 (K w).one_mem

omit hs

def charge (u : Fin n → ℤ) (v : Place F) (x : H v) :=
  ∑ a ∈ Finset.univ.image u, a * amount k hv u a v x

def weight (u : Fin n → ℤ) (x : Ad K) :=
  ∑ a ∈ Finset.univ.image u, a * ∑ᶠ v, amount k hv u a v (x v)

include hs

lemma charge_mul (v : Place F) (x y : H v) :
    charge k hv u v (x*y) = charge k hv u v x + charge k hv u v y := by
  simp only [charge,amt_mul k hv hs,mul_add,Finset.sum_add_distrib]

lemma charge_unit (v : Place F) (x : H v) (hx : x ∈ K v) :
    charge k hv u v x = 0 := by
  simp [charge,fun a => amt_zero k hv hs a v x hx]

lemma weight_mul (x y : Ad K) :
    weight k hv u (x*y) = weight k hv u x + weight k hv u y := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add,← finsum_add_distrib (amt_support k hv hs a x) (amt_support k hv hs a y)]
  exact congrArg (a * ·) (finsum_congr fun v => amt_mul k hv hs a v _ _)

lemma weight_unit (x : Ad K) (hx : ∀ v, x v ∈ K v) :
    weight k hv u x = 0 := by
  simp [weight,fun a v => amt_zero k hv hs a v (x v) (hx v)]

lemma weight_single (v : Place F) (x : H v) :
    weight k hv u (RestrictedProduct.mulSingle K v x) = charge k hv u v x := by
  simp only [weight,charge,amt_single k hv hs]

lemma weight_rat [AlgebraicCurve.IsCurveOver k F] (v₀ : Place F) (x : Ad K)
    (hx : rationalAd σ x) : weight k hv u x = 0 := by
  simp [weight,fun a => amt_rat k hv hs a hx v₀]

omit hs in
lemma block_sum (e : Fin n → ℤ) :
    (∑ a ∈ Finset.univ.image u, a * ∑ i, if u i = a then e i else 0) =
    ∑ i, e i * u i := by
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  · simp [mul_comm]
  intro b _ hn
  rw [ite_eq_right (Ne.symm hn)]

lemma charge_upper {w : Fin n → Lattice r} {h e : Lattice r} (v : Place F)
    {t : TMA.E (V v)} (ht : EisSat.unif (V v) t)
    {b : H v} (hb : SatakeSection.Upper t w h b e) :
    charge k hv u v b = (∑ i, grade w e i * u i) * (Order.curve v k).deg := by
  unfold charge
  rw [← block_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [amount,bd_upper _ _ ht.2.1 hb,valu_uniform k (hv v) (hs.cmp v) ht,mul_assoc]

end
end EisMod
end

section
namespace EisMod
noncomputable section
open SatakeData SatakeData.Cartan ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle EisFlag EisSat USieg
open scoped Classical
variable {n r : ℕ} {F : Type} [Field F]
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {u : Fin n → ℤ}
    {S : Set (MvPolynomial (Bi n) ℤ)}
    {G G₀ : Subgroup (TMA.U (Fin n) (TMA.B F))}
    {w : Fin n → Lattice r} {D D₀ : Finset (Lattice r × Lattice r)}
    {c h : Lattice r}

def blockEqs (S : Set (MvPolynomial (Bi n) ℤ)) (u : Fin n → ℤ) :=
  S ∪ {f | ∃ i j, u i ≠ u j ∧ f = MvPolynomial.X (true,i,j)}

theorem blockEqs_iff {E : Type} [Field E] (x : TMA.U (Fin n) E) :
    ICv.good (blockEqs S u) x ↔ ICv.good S x ∧ (∀ i j, u i ≠ u j → x.val i j = 0) := by
  refine ⟨fun hx => ⟨fun f hf => hx f (.inl hf),fun i j h => ?_⟩,fun ⟨hx,he⟩ f hf => ?_⟩
  · have := hx _ (.inr ⟨i,j,h,rfl⟩)
    simpa [ICv.ev,ICv.coord] using this
  rcases hf with hf|⟨i,j,h,rfl⟩
  · exact hx f hf
  simp [ICv.ev,ICv.coord,he i j h]

theorem splitLocal (hg : ∀ g, g ∈ G ↔ ICv.good S g)
    (hg₀ : ∀ g, g ∈ G₀ ↔ g ∈ G ∧ ∀ i j, grade w c i ≠ grade w c j → g.val i j = 0)
    (hl₀ : ∀ v x, x ∈ H v ↔ (ICv.good S x ∧ x.val ∈ closure
      {a | ∃ y, RadA.desc σ y ∧ ∀ i j, a i j = TMA.coeV (V v) (y i j)}) ∧
      ∀ i j, grade w c i ≠ grade w c j → x.val i j = 0) :
    (∀ g, g ∈ G₀ ↔ ICv.good (blockEqs S (grade w c)) g) ∧
    Local (blockEqs S (grade w c)) σ V H := by
  constructor
  · intro g
    rw [hg₀,hg,blockEqs_iff]
  intro v g
  rw [hl₀,blockEqs_iff]
  tauto

theorem card_degree (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : Place F) :
    EisSat.q v = p ^ (Order.curve v (ZMod p)).deg := by
  let t := Order.curve v (ZMod p)
  let _ : Finite t.ResidueField := FrobWork.residue_finite F (ZMod p) v
  let _ := Fintype.ofFinite t.ResidueField
  change Nat.card t.ResidueField = p ^ Module.finrank (ZMod p) t.ResidueField
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]

theorem root_choice (p : ℕ) [Fact p.Prime] {N : ℤ} (hp : 0 < N) :
    ∃ z : ℂ, z ≠ 0 ∧ z ^ N = (Real.sqrt (p : ℝ) : ℂ) := by
  have hn : 0 < N.toNat := by omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (Real.sqrt (p : ℝ) : ℂ) hn
  refine ⟨z,fun h => ?_,?_⟩
  · rw [h, zero_pow hn.ne'] at hz
    exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)).ne') hz.symm
  rw [← Int.toNat_of_nonneg hp.le,zpow_natCast,hz]

lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    Real.sqrt (x^d) = (Real.sqrt x)^d := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hx,
    mul_comm, Real.rpow_mul_natCast hx]

theorem scale (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {N : ℤ} {z : ℂ} (hz : z ^ N = (Real.sqrt (p : ℝ) : ℂ)) (v : Place F) (m : ℤ) :
    z ^ (-(N * m * (Order.curve v (ZMod p)).deg)) = EisSat.Q v ^ (-m) := by
  let d := (Order.curve v (ZMod p)).deg
  have he : -(N*m*d) = N*(d*(-m)) := by ring
  rw [he,zpow_mul,zpow_mul,zpow_natCast,hz,EisSat.Q,card_degree p,Nat.cast_pow,
    sqrt_pow_nat _ (Nat.cast_nonneg _),Complex.ofReal_pow]

end
end EisMod
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]
variable [AlgebraicCurve.IsCurveOver k F]

/-- Normalize the ideal of Plücker coordinates by one nonzero coordinate.
Its effective divisor has degree exactly the negative of the height. -/
theorem ratio_divisor (Y : Matrix I (Fin n) F) (t : I → Fin n) (ht : minor Y t ≠ 0) :
    ∃ D : AlgebraicCurve.Divisor k F, (∀ w, 0 ≤ D w) ∧
      AlgebraicCurve.Divisor.degree D = -height k Y 1 ∧
      ∀ u : I → Fin n, minor Y u ≠ 0 →
        ∀ w, -D w ≤ w.ord (minor Y u / minor Y t) := by
  let e := Scalar.curveEquiv k F
  have hs : Function.HasFiniteSupport (vall k Y 1 ∘ e.symm) :=
    (vall_finite k Y 1 ⟨t,ht⟩ Almost.one).preimage e.symm.injective.injOn
  let M : AlgebraicCurve.Divisor k F := Finsupp.ofSupportFinite (vall k Y 1 ∘ e.symm) hs
  have hM (v : Place F) : M (e v) = vall k Y 1 v := by
    change vall k Y 1 (e.symm (e v)) = _
    rw [e.symm_apply_apply]
  have hd : AlgebraicCurve.Divisor.degree M = height k Y 1 := by
    rw [GRSingle.Scalar.degree_finsum,← finsum_comp_equiv e]
    exact finsum_congr fun v => by rw [hM,mul_comm]; rfl
  obtain ⟨P,hP,hp⟩ := AlgebraicCurve.HasPrincipalDivisors.exists_divisor (K := k) _ ht
  refine ⟨P-M,?_,by rw [map_sub,hp,hd,zero_sub],?_⟩
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [Finsupp.sub_apply,hP,hM]
    exact sub_nonneg.mpr (vall_one_le k Y v t ht)
  intro u hu w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [Finsupp.sub_apply,hP,hM,div_eq_mul_inv,(e v).ord_mul hu (inv_ne_zero ht),
    (e v).ord_inv,neg_sub]
  have h : vall k Y 1 v ≤ (e v).ord (minor Y u) := vall_one_le k Y v u hu
  omega

/-- Every affine chart of the Plücker image has bounded coordinates in
a single finite Riemann–Roch space, uniformly over the chart chosen. -/
theorem ratios_finite (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (x : Family F n) (hx : Almost x) (L : ℤ) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ S : Set F, S.Finite ∧ ∀ (Y : Matrix I (Fin n) F), L ≤ height k Y x →
      ∀ t : I → Fin n, minor Y t ≠ 0 → ∀ u : I → Fin n, minor Y u / minor Y t ∈ S := by
  obtain ⟨C,hC⟩ := height_bound k x hx I
  obtain ⟨E,hE⟩ := GRSingle.Scalar.effective_bound hg.1.some (C-L)
  refine ⟨_,Scalar.rr_finite k hg E,?_⟩
  intro Y hY t ht u
  obtain ⟨D,hD,hd,hr⟩ := ratio_divisor k Y t ht
  have he : ∀ w, D w ≤ E w := by
    apply hE D hD
    have := hC Y ⟨t,ht⟩
    omega
  apply AlgebraicCurve.mem_lSpace_iff_ord.mpr
  by_cases hu : minor Y u = 0
  · exact Or.inl (by rw [hu,zero_div])
  exact Or.inr fun w => (neg_le_neg (he w)).trans (hr u hu w)
end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F]

/-- Redundant homogeneous coordinates avoid making any arbitrary pivot choices. -/
def charts (Y : Matrix I (Fin n) F) (t u : I → Fin n) := minor Y u / minor Y t

theorem normalized_entry (Y : Matrix I (Fin n) F) (t : I → Fin n) (ht : minor Y t ≠ 0)
    (i : I) (j : Fin n) :
    ((Y.submatrix id t)⁻¹ * Y) i j = charts Y t (Function.update t i j) := by
  let A := Y.submatrix id t
  have h : IsUnit A.det := isUnit_iff_ne_zero.mpr ht
  have hu : A.updateCol i (Y.col j) = Y.submatrix id (Function.update t i j) := by
    ext a b
    by_cases hb : b = i
    · simp [hb]
    · simp [A,hb]
  apply (eq_div_iff ht).mpr
  have he := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A (Y.col j) h) i
  rw [Matrix.cramer_apply,hu] at he
  rw [mul_comm]
  exact he

theorem charts_eq (Y Z : Matrix I (Fin n) F) (h : Full Y) (he : charts Y = charts Z) :
    ∃ A : Matrix I I F, Y = A*Z := by
  obtain ⟨t,ht⟩ := h
  have hz : minor Z t ≠ 0 := by
    intro hz
    have := congrFun (congrFun he t) t
    rw [charts,charts,div_self ht,hz,zero_div] at this
    exact one_ne_zero this
  have hx : (Y.submatrix id t)⁻¹ * Y = (Z.submatrix id t)⁻¹ * Z := by
    ext i j
    rw [normalized_entry Y t ht,normalized_entry Z t hz,he]
  refine ⟨Y.submatrix id t * (Z.submatrix id t)⁻¹,?_⟩
  rw [Matrix.mul_assoc,←hx,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)]

/-- A column that is nonzero appears in an invertible minor. -/
theorem minor_through (Y : Matrix I (Fin n) F) (h : Full Y) (i : I) (j : Fin n)
    (hij : Y i j ≠ 0) : ∃ t, minor Y t ≠ 0 ∧ j ∈ Set.range t := by
  obtain ⟨t,ht⟩ := h
  by_contra! hbad
  let A := Y.submatrix id t
  have hz (l : I) : (A⁻¹ * Y) l j = 0 := by
    rw [normalized_entry Y t ht,charts]
    have he : minor Y (Function.update t l j) = 0 := by
      by_contra hh
      exact hbad _ hh ⟨l,Function.update_self _ _ _⟩
    rw [he,zero_div]
  apply hij
  have he := Matrix.mul_nonsing_inv_cancel_left A Y (isUnit_iff_ne_zero.mpr ht)
  rw [←he,Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hz l)

variable (k : Type) [Field k] [Finite k] [Algebra k F] [AlgebraicCurve.IsCurveOver k F]

theorem charts_finite (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (x : Family F n) (hx : Almost x) (L : ℤ) (I : Type) [Fintype I] [DecidableEq I] :
    (charts '' {Y : Matrix I (Fin n) F | L ≤ height k Y x}).Finite := by
  obtain ⟨S,hs,h⟩ := ratios_finite k hg x hx L I
  let B := insert (0 : F) S
  have hb : B.Finite := hs.insert _
  refine (Set.Finite.pi' (fun _ : I → Fin n =>
    Set.Finite.pi' (fun _ : I → Fin n => hb))).subset ?_
  rintro c ⟨Y,hY,rfl⟩ t u
  by_cases ht : minor Y t = 0
  · simp [charts,ht,B]
  exact Set.mem_insert_of_mem _ (h Y hY t ht u)
end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {n : ℕ} {F : Type} [Field F]
variable (e : Fin n → ℤ)

abbrev Tail (e : Fin n → ℤ) (i : Fin n) := {j : Fin n // e j ≤ e i}

def tailRows (K : Type) [Field K] (e : Fin n → ℤ) (i : Fin n) :=
  rows K (Subtype.val : Tail e i → Fin n)

theorem tail_full (K : Type) [Field K] (e : Fin n → ℤ) (i : Fin n) :
    Full (tailRows K e i) := rows_full _ Subtype.val_injective

theorem tail_mul (i : Fin n) (A : Matrix (Fin n) (Fin n) F) (a : Tail e i) (j : Fin n) :
    (tailRows F e i * A) a j = A a.val j := by
  rw [tailRows,rows_mul]
  rfl

def upper (A : Matrix (Fin n) (Fin n) F) := ∀ i j, e i < e j → A i j = 0

def ratFamily (T : MatGroup n F) : Family F n := fun v => atLocal v T

def flags (T : MatGroup n F) (i : Fin n) :=
  charts (tailRows F e i * T.val)

theorem flags_eq (T U : MatGroup n F) (h : flags e T = flags e U) :
    upper e (T*U⁻¹).val := by
  intro i j hij
  obtain ⟨A,hA⟩ := charts_eq _ _ ((tail_full F e i).right T) (congrFun h i)
  let a : Tail e i := ⟨i,le_rfl⟩
  have he : tailRows F e i * (T*U⁻¹).val = A * tailRows F e i := by
    rw [Units.val_mul,← Matrix.mul_assoc,hA,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
  change (T*U⁻¹).val a.val j = 0
  rw [← tail_mul e i (T*U⁻¹).val a j,he,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hne : l.val ≠ j := fun h => (ne_of_lt (lt_of_le_of_lt l.property hij)) (congrArg e h)
  rw [tailRows,rows_apply,ite_eq_right hne,mul_zero]

variable (k : Type) [Field k] [Finite k] [Algebra k F]

def cost (k : Type) [Field k] [Finite k] [Algebra k F]
    (e : Fin n → ℤ) (x : Family F n) : ℤ := -∑ i, height k (tailRows F e i) x

theorem cost_rat (x : Family F n) (T : MatGroup n F) :
    cost k e (ratFamily T*x) = -∑ i, height k (tailRows F e i * T.val) x := by
  simp only [cost,height_right]
  rfl

variable [AlgebraicCurve.IsCurveOver k F]

/-- Northcott finiteness for the flag variety relative to an arbitrary
adelic basepoint. Each tail has an independent upper bound, so a lower
bound on their sum gives a lower bound on each one. -/
theorem flags_finite (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (x : Family F n) (hx : Almost x) (L : ℤ) :
    (flags e '' {T : MatGroup n F | cost k e (ratFamily T*x) ≤ L}).Finite := by
  choose C hC using fun i => height_bound k x hx (Tail e i)
  let B (i : Fin n) := C i - (∑ j, C j) - L
  refine (Set.Finite.pi' (fun i => charts_finite k hg x hx (B i) (Tail e i))).subset ?_
  rintro _ ⟨T,hT,rfl⟩ i
  let Y (j : Fin n) := tailRows F e j * T.val
  refine ⟨Y i,?_,rfl⟩
  have hp (j : Fin n) : 0 ≤ C j - height k (Y j) x := by
    have hj : Full (Y j) := (tail_full F e j).right T
    have := hC j _ hj
    have := height_one_nonpos k _ hj
    omega
  have hh := Finset.single_le_sum (f := fun j => C j - height k (Y j) x)
    (fun j _ => hp j) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at hh
  change cost k e (ratFamily T*x) ≤ L at hT
  rw [cost_rat] at hT
  change -(∑ j, height k (Y j) x) ≤ L at hT
  change C i - (∑ j, C j) - L ≤ height k (Y i) x
  omega

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {n : ℕ} {F : Type} [Field F]
variable (e : Fin n → ℤ)

theorem tail_factor {P : MatGroup n F} (hp : upper e P.val) (i : Fin n) :
    ∃ A : Matrix (Tail e i) (Tail e i) F, A.det ≠ 0 ∧ tailRows F e i * P.val = A * tailRows F e i := by
  let A : Matrix (Tail e i) (Tail e i) F := P.val.submatrix Subtype.val Subtype.val
  have he : tailRows F e i * P.val = A * tailRows F e i := by
    ext a j
    rw [tail_mul,Matrix.mul_apply]
    by_cases hj : e j ≤ e i
    · let b : Tail e i := ⟨j,hj⟩
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) ?_,tailRows,rows_apply,
        ite_eq_left (show b.val = j from rfl),mul_one]
      · rfl
      intro l _ hne
      have hne' : l.val ≠ j := fun h => hne (Subtype.ext h)
      rw [tailRows,rows_apply,ite_eq_right hne',mul_zero]
    rw [hp _ _ (lt_of_le_of_lt a.property (lt_of_not_ge hj))]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : l.val ≠ j := fun h => hj (h ▸ l.property)
    rw [tailRows,rows_apply,ite_eq_right hne,mul_zero]
  obtain ⟨u,hu⟩ := (tail_full F e i).right P
  rw [he,minor_left] at hu
  exact ⟨A,(mul_ne_zero_iff.mp hu).1,he⟩

variable (k : Type) [Field k] [Finite k] [Algebra k F]

theorem mn_left_factor {I : Type} [Fintype I] [DecidableEq I] {v : Place F}
    {Y : Matrix I (Fin n) (LocalField v)} (h : Full Y)
    (A : Matrix I I (LocalField v)) (ha : A.det ≠ 0) :
    mn k v (A * Y) = vo k v A.det + mn k v Y := by
  obtain ⟨u,hu,he⟩ := mn_attained k h
  have hm : minor (A*Y) u ≠ 0 := by rw [minor_left]; exact mul_ne_zero ha hu
  apply le_antisymm
  · have := mn_le k hm
    rwa [minor_left,vo_mul k ha hu,← he] at this
  refine le_mn k ⟨u,hm⟩ fun t ht => ?_
  rw [minor_left] at ht ⊢
  have ht' := (mul_ne_zero_iff.mp ht).2
  rw [vo_mul k ha ht']
  exact add_le_add_right (mn_le k ht') _

theorem vall_upper (i : Fin n) (P x : Family F n) (v : Place F)
    (hp : upper e (P v).val) :
    vall k (tailRows F e i) (P*x) v =
      vall k (tailRows F e i) P v + vall k (tailRows F e i) x v := by
  obtain ⟨A,ha,he⟩ := tail_factor e hp i
  have he' : (rows (LocalField v) (Subtype.val : Tail e i → Fin n)) * (P v).val =
      A * rows (LocalField v) (Subtype.val : Tail e i → Fin n) := he
  unfold vall entry tailRows
  rw [map_rows,Pi.mul_apply,Units.val_mul,← Matrix.mul_assoc,he',Matrix.mul_assoc,
    mn_left_factor k ((rows_full (Subtype.val : Tail e i → Fin n) Subtype.val_injective).right (x v)) A ha,
    mn_left_factor k (rows_full (Subtype.val : Tail e i → Fin n) Subtype.val_injective) A ha,mn_rows k v _ Subtype.val_injective,add_zero]

theorem cost_integral (x B : Family F n) (hB : ∀ v, B v ∈ integralGL (LocalIntegers v) n) :
    cost k e (x*B) = cost k e x := by
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => finsum_congr fun v => ?_
  have he : entry (tailRows F e i) (x*B) v = entry (tailRows F e i) x v * (B v).val := by
    rw [entry,entry,Pi.mul_apply,Units.val_mul,Matrix.mul_assoc]
  rw [vall,he,mn_integral k ((tail_full F e i).entry x v) (hB v)]
  rfl

variable [AlgebraicCurve.IsCurveOver k F]

theorem cost_add (P x : Family F n) (hp : ∀ v, upper e (P v).val)
    (hi : Almost P) (hx : Almost x) : cost k e (P*x) = cost k e P + cost k e x := by
  have hh (i : Fin n) : height k (tailRows F e i) (P*x) =
      height k (tailRows F e i) P + height k (tailRows F e i) x := by
    unfold height
    rw [← finsum_add_distrib (finite_weight k (vall_finite k _ _ (tail_full F e i) hi))
      (finite_weight k (vall_finite k _ _ (tail_full F e i) hx))]
    exact finsum_congr fun v => by rw [vall_upper e k i P x v (hp v),add_mul]
  simp only [cost,hh,Finset.sum_add_distrib,neg_add]

theorem cost_zero (T : MatGroup n F) (ht : upper e T.val) : cost k e (ratFamily T) = 0 := by
  rw [← mul_one (ratFamily T),cost_rat]
  apply neg_eq_zero.mpr
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨A,ha,he⟩ := tail_factor e ht i
  rw [he,height_left k _ _ (tail_full F e i) Almost.one A ha]
  exact height_rows k _ Subtype.val_injective

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
  {c : MatGroup n (TMA.B F)}
  {V : Place F → ValuationSubring (TMA.B F)}
  {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}

def box (K : ∀ v, Subgroup (L v)) : Subgroup (USieg.Ad K) where
  carrier := {a | ∀ v, a v ∈ K v}
  one_mem' v := (K v).one_mem
  mul_mem' ha hb v := (K v).mul_mem (ha v) (hb v)
  inv_mem' ha v := (K v).inv_mem (ha v)

variable (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
  (R : USieg.Ad K →* Family F n)
  (hR : ∀ (x : USieg.Ad K) v, SieD.changeBasis c v (V v) (hv v) (R x v) = (x v).val)
include hR

open Matrix.GeneralLinearGroup in
theorem translated_integral_open (a : USieg.Ad K) (v : Place F) :
    IsOpen {x : USieg.Ad K | R (a⁻¹*x) v ∈ integralGL (LocalIntegers v) n} := by
  let b := map (TMA.coeV (V v)) c
  let f (x : USieg.Ad K) := b⁻¹ * ((a v)⁻¹ * x v).val * b
  have he (x) : f x = map (SieD.inc v (V v) (hv v)) (R (a⁻¹*x) v) := by
    change b⁻¹ * ((a⁻¹*x) v).val * b = _
    rw [←hR,SieD.change_eq]
    change b⁻¹ * (b * _ * b⁻¹) * b = _
    rw [←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  have hf : Continuous f := by
    have ht : Continuous (fun x : USieg.Ad K => ((a v)⁻¹ * x v).val) :=
      continuous_subtype_val.comp (continuous_const.mul (RestrictedProduct.continuous_eval v))
    exact (continuous_const.mul ht).mul continuous_const
  have hO : IsOpen (TMA.O (V v) : Set (TMA.E (V v))) := Valued.isOpen_valuationSubring _
  have heq : {x : USieg.Ad K | R (a⁻¹*x) v ∈ integralGL (LocalIntegers v) n} =
      ⋂ i, ⋂ j, {x : USieg.Ad K | (f x).val i j ∈ TMA.O (V v) ∧ (f x).inv i j ∈ TMA.O (V v)} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,he]
    constructor
    · intro hx i j
      exact ⟨(SieD.inc_int v (V v) (hv v) _).mpr (hx.1 i j),
        (SieD.inc_int v (V v) (hv v) _).mpr (hx.2 i j)⟩
    intro hx
    exact ⟨fun i j => (SieD.inc_int v (V v) (hv v) _).mp (hx i j).1,
      fun i j => (SieD.inc_int v (V v) (hv v) _).mp (hx i j).2⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (hO.preimage ((Units.continuous_val.comp hf).matrix_elem i j)).inter
      (hO.preimage ((Units.continuous_coe_inv.comp hf).matrix_elem i j))

/- On the original integral level the descended matrix is integral away
from finitely many places. At the remaining places a finite open cover
suffices to obtain a finite set of values for the cost. -/
set_option maxHeartbeats 800000 in
theorem box_finite (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hK : ∀ v, IsCompact (K v : Set (L v)))
    (k : Type) [Field k] [Finite k] [Algebra k F] (e : Fin n → ℤ) (x : USieg.Ad K) :
    ((fun a => cost k e (R (x*a))) '' (box K : Set (USieg.Ad K))).Finite := by
  let good := {v | ∀ z, z ∈ integralGL (LocalIntegers v) n ↔
    TMA.intPair (TMA.O (V v)) (SieD.changeBasis c v (V v) (hv v) z)}
  have hf : goodᶜ.Finite := mem_cofinite.mp (SieD.change_integral c p V hv)
  let : Finite ↥(goodᶜ) := hf
  let U (a : box K) := ⋂ v : ↥(goodᶜ), {b : USieg.Ad K |
    R (a.val⁻¹*b) v.val ∈ integralGL (LocalIntegers v.val) n}
  have ho (a) : IsOpen (U a) :=
    isOpen_iInter_of_finite fun v => translated_integral_open hv R hR a.val v.val
  have hc : IsCompact (box K : Set (USieg.Ad K)) :=
    ULevel.closedBoxCompact (fun v => ↥(L v)) (fun v => (K v : Set (L v))) _ Set.univ
      (by simp) hK (fun _ _ => rfl)
  have hs : (box K : Set (USieg.Ad K)) ⊆ ⋃ a, U a := by
    intro b hb
    refine Set.mem_iUnion.mpr ⟨⟨b,hb⟩,Set.mem_iInter.mpr fun v => ?_⟩
    change R (b⁻¹*b) v.val ∈ integralGL (LocalIntegers v.val) n
    rw [inv_mul_cancel,map_one,Pi.one_apply]
    exact Subgroup.one_mem _
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho hs
  refine (t.finite_toSet.image (fun a => cost k e (R (x*a.val)))).subset ?_
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨a,ha,hu⟩ := Set.mem_iUnion₂.mp (ht hb)
  have hi (v) : R (a.val⁻¹*b) v ∈ integralGL (LocalIntegers v) n := by
    by_cases h : v ∈ good
    · rw [h,hR]
      have h₀ : (a.val⁻¹*b) v ∈ K v := (K v).mul_mem ((K v).inv_mem (a.property v)) (hb v)
      have h₁ := (hk v _).mp h₀
      exact ⟨fun i j => (h₁ i j).1,fun i j => (h₁ i j).2⟩
    exact Set.mem_iInter.mp hu ⟨v,h⟩
  refine ⟨a,ha,?_⟩
  change cost k e (R (x*a.val)) = cost k e (R (x*b))
  rw [←cost_integral e k (R (x*a.val)) _ hi,←map_mul,mul_assoc,mul_inv_cancel_left]

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {n : ℕ} {F : Type} [Field F]
variable (e : Fin n → ℤ)

/-- The tail of a weight filtration minimizes the sum of the weights.
Selecting any column outside it makes the comparison strict. -/
theorem weight_min (i : Fin n) (t : Tail e i → Fin n) (ht : Function.Injective t) :
    (∑ a : Tail e i, e a.val) ≤ (∑ a, e (t a)) ∧
    ∀ a, e i < e (t a) → (∑ a : Tail e i, e a.val) < ∑ a, e (t a) := by
  let d (j : Fin n) := max 0 (e i - e j)
  have ho : (∑ a, d (t a)) ≤ ∑ a : Tail e i, d a.val := by
    rw [← Finset.sum_image (f := d) (g := t) ht.injOn,
      ← Finset.sum_image (f := d) (g := (Subtype.val : Tail e i → Fin n))
        Subtype.val_injective.injOn]
    refine le_trans (b := ∑ j, d j)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_max_left _ _))
      (le_of_eq (Finset.sum_subset (Finset.subset_univ _) ?_).symm)
    intro j _ hj
    have h : ¬ e j ≤ e i := fun h => hj (Finset.mem_image.mpr ⟨⟨j,h⟩,Finset.mem_univ _,rfl⟩)
    unfold d
    omega
  have he : (∑ a : Tail e i, e a.val) = ∑ a : Tail e i, (e i - d a.val) := by
    apply Finset.sum_congr rfl
    intro a _
    have : e a.val ≤ e i := a.property
    unfold d
    omega
  have hu : (∑ a : Tail e i, e a.val) ≤ ∑ a, (e i - d (t a)) := by
    rw [he,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    exact sub_le_sub_left ho _
  have hl (a) (_ : a ∈ (Finset.univ : Finset (Tail e i))) :
      e i - d (t a) ≤ e (t a) := by unfold d; omega
  refine ⟨hu.trans (Finset.sum_le_sum hl),fun a ha => hu.trans_lt (Finset.sum_lt_sum hl ?_)⟩
  exact ⟨a,Finset.mem_univ _,by unfold d; omega⟩

/-- A matrix not preserving the flag admits a strictly larger simultaneous
minor weight, with all the other tails contributing at least their baseline. -/
theorem weight_escape (T : MatGroup n F) (h : ¬ upper e T.val) :
    ∃ t : ∀ i, Tail e i → Fin n,
      (∀ i, minor (tailRows F e i * T.val) (t i) ≠ 0) ∧
      (∑ i, ∑ a : Tail e i, e a.val) < (∑ i, ∑ a, e (t i a)) := by
  unfold upper at h
  push Not at h
  obtain ⟨i,j,hij,ht⟩ := h
  have hf (l) := (tail_full F e l).right T
  have hb (l : Fin n) : ∃ u, minor (tailRows F e l * T.val) u ≠ 0 ∧
      (l = i → j ∈ Set.range u) := by
    by_cases hl : l = i
    · subst l
      obtain ⟨u,hu,hj⟩ := minor_through _ (hf i) ⟨i,le_rfl⟩ j (by rw [tail_mul]; exact ht)
      exact ⟨u,hu,fun _ => hj⟩
    obtain ⟨u,hu⟩ := hf l
    exact ⟨u,hu,fun h => (hl h).elim⟩
  choose t hm hj using hb
  refine ⟨t,hm,Finset.sum_lt_sum (fun l _ => (weight_min e l (t l) (minor_injective (hm l))).1) ?_⟩
  obtain ⟨a,ha⟩ := hj i rfl
  exact ⟨i,Finset.mem_univ _,(weight_min e i (t i) (minor_injective (hm i))).2 a (ha.symm ▸ hij)⟩

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] (e : Fin n → ℤ)
variable (k : Type) [Field k] [Finite k] [Algebra k F]

def descending (w : Place F) (s : Fˣ) : Family F n :=
  scaled w (fun i => s ^ (-e i))

theorem descending_ord (w : Place F) (s : Fˣ) {I : Type} [Fintype I] (t : I → Fin n) :
    (∑ i, (Order.curve w k).ord (s ^ (-e (t i))).val) * (Order.curve w k).deg =
      -((∑ i, e (t i)) * ((Order.curve w k).ord s.val * (Order.curve w k).deg)) := by
  simp only [Units.val_zpow_eq_zpow_val,(Order.curve w k).ord_zpow,neg_mul,
    Finset.sum_neg_distrib,← Finset.sum_mul,mul_assoc]

variable [AlgebraicCurve.IsCurveOver k F]

theorem cost_descending (w : Place F) (s : Fˣ) :
    cost k e (descending e w s) = (∑ i, ∑ a : Tail e i, e a.val) *
      ((Order.curve w k).ord s.val * (Order.curve w k).deg) := by
  unfold cost descending tailRows
  have hh (i) := height_rows_scaled k w (fun j => s ^ (-e j))
    (Subtype.val : Tail e i → Fin n) Subtype.val_injective
  simp_rw [hh,descending_ord e k w s]
  rw [Finset.sum_neg_distrib,neg_neg,Finset.sum_mul]

theorem descending_bound (w : Place F) (s : Fˣ) (T : MatGroup n F)
    (t : ∀ i, Tail e i → Fin n) (ht : ∀ i, minor (tailRows F e i * T.val) (t i) ≠ 0) :
    (∑ i, ∑ a, e (t i a)) * ((Order.curve w k).ord s.val * (Order.curve w k).deg) ≤
      cost k e (ratFamily T * descending e w s) := by
  rw [cost_rat,le_neg,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← descending_ord e k w s (t i)]
  exact height_scaled_le k _ w _ _ (ht i)

theorem shift_cost (x : Family F n) (hx : Almost x) :
    ∃ C : ℤ, ∀ y : Family F n, Almost y → cost k e y ≤ C + cost k e (y*x) := by
  choose B hB using fun i => height_shift k x hx (Tail e i)
  refine ⟨∑ i, B i, fun y hy => ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hB i _ y (tail_full F e i) hy)
  rw [Finset.sum_add_distrib] at h
  unfold cost
  omega

/-- After a long enough diagonal shift, every rational point not preserving
the filtration has cost larger than the diagonal by any prescribed amount. -/
theorem escape (w : Place F) (x : Family F n) (hx : Almost x) (L : ℤ) :
    ∃ s : Fˣ, ∀ T : MatGroup n F, ¬ upper e T.val → Almost (ratFamily T) →
      cost k e (descending e w s) + L < cost k e (ratFamily T * descending e w s * x) := by
  obtain ⟨C,hC⟩ := shift_cost e k x hx
  obtain ⟨a,ha,ho⟩ := GRSingle.Lattice.order_value (Order.curve w k) (|C+L|+1)
  let s := Units.mk0 a ha
  let d := (Order.curve w k).ord s.val * (Order.curve w k).deg
  have hd : |C+L| + 1 ≤ d := by
    change _ ≤ (Order.curve w k).ord a * _
    rw [ho]
    exact le_mul_of_one_le_right (by positivity) (by
      have := GRSingle.Scalar.deg_pos (Order.curve w k)
      omega)
  have hpos := abs_nonneg (C+L)
  have hle := le_abs_self (C+L)
  refine ⟨s,fun T hu hi => ?_⟩
  obtain ⟨t,ht,h⟩ := weight_escape e T hu
  have hm := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt h) (show 0 ≤ d by omega)
  rw [add_mul,one_mul] at hm
  have hb := descending_bound e k w s T t ht
  have hc := hC _ (hi.mul (almost_scaled w (fun i => s ^ (-e i))))
  rw [cost_descending]
  change cost k e (ratFamily T * descending e w s) ≤
    C + cost k e (ratFamily T * descending e w s * x) at hc
  unfold d at *
  omega

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open LiuWeyl.WN SatakeData
open scoped Classical
variable {F : Type} [Field F] {n r : ℕ}

theorem upper_map {E : Type} [Field E] (e : Fin n → ℤ) (i : F →+* E) (A : MatGroup n F) :
    High e 0 (Matrix.GeneralLinearGroup.map i A).val ↔ upper e A.val := by
  constructor
  · intro h a b hab
    exact (map_eq_zero i).mp (h a b (sub_neg.mpr hab))
  intro h a b hab
  exact (map_eq_zero i).mpr (h a b (sub_neg.mp hab))

theorem upper_conj (e : Fin n → ℤ) (b A : MatGroup n F) (hb : High e 0 b.val) :
    High e 0 (b * A * b⁻¹).val ↔ High e 0 A.val := by
  have hi : High e 0 (b⁻¹).val := EisSat.high_inv hb
  constructor
  · intro h
    have h' : High e 0 (b⁻¹ * (b * A * b⁻¹) * b).val := High.mul (High.mul hi h) hb
    rwa [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at h'
  exact fun h => High.mul (High.mul hb h) hi

variable {c : MatGroup n (TMA.B F)}
  {V : Place F → ValuationSubring (TMA.B F)}
  {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {w : Fin n → Lattice r} {b : Lattice r}
  (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
  (R : USieg.Ad K →* Family F n)
  (hR : ∀ (x : USieg.Ad K) v, SieD.changeBasis c v (V v) (hv v) (R x v) = (x v).val)
  (hcs : ∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i)
  (hb : ∀ g i, grade w b (σ g i) = grade w b i)

include hR hcs hb

theorem par_iff (x : USieg.Ad K) :
    x ∈ EisSat.fullPar K (grade w b) ↔ ∀ v, upper (grade w b) (R x v).val := by
  have hc : upper (grade w b) c.val := by
    intro i j hij
    by_contra he
    obtain ⟨g,rfl⟩ := hcs i j he
    exact (ne_of_lt hij) (hb g j)
  apply forall_congr'
  intro v
  change High (grade w b) 0 (x v).val.val ↔ _
  rw [← hR,SieD.change_eq,upper_conj _ _ _ ((upper_map _ _ _).mpr hc),upper_map]

theorem step_position {v₀ : Place F} {s : Fˣ} {t : USieg.Ad K}
    (ht : USieg.step w v₀ s b t) : R t = descending (grade w b) v₀ s := by
  have hneg : ∀ g i, grade w (-b) (σ g i) = grade w (-b) i := by
    intro g i
    rw [USieg.grade_neg',USieg.grade_neg',hb]
  have ht' : USieg.step w v₀ s (- -b) t := by rwa [neg_neg]
  funext v
  apply SieD.change_inj c v (V v) (hv v)
  rw [hR,SieD.step_at V hv hcs hneg ht' v]
  simp_rw [USieg.grade_neg']
  rfl

omit hR hcs hb in
theorem step_par {v₀ : Place F} {s : Fˣ} {t : USieg.Ad K}
    (ht : USieg.step w v₀ s b t) : t ∈ EisSat.fullPar K (grade w b) := by
  intro v
  by_cases he : v = v₀
  · subst v
    intro i j hij
    rw [ht.2]
    exact Matrix.diagonal_apply_ne _ (fun h => (ne_of_lt (sub_neg.mp hij)) (congrArg _ h))
  rw [ht.1 v he]
  exact (EisSat.par _ _).one_mem

omit hR hcs hb in
theorem upper_rat (e : Fin n → ℤ) (v : Place F) (T : MatGroup n F) :
    upper e (ratFamily T v).val ↔ upper e T.val := by
  constructor
  · intro h i j hij
    exact (map_eq_zero (embedLocal v)).mp (h i j hij)
  intro h i j hij
  exact (map_eq_zero (embedLocal v)).mpr (h i j hij)

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open scoped Classical

/-- Taking the maximum over the original compact level makes the
height right invariant. Subtract the maximum at the identity so its
restriction to the parabolic is exactly the original character. -/
theorem normalize_cost {A : Type} [Group A] (P B : Subgroup A) (f : A → ℤ)
    (hp : ∀ p ∈ P, ∀ x, f (p*x) = f p + f x)
    (hf : ∀ x, ((fun b => f (x*b)) '' (B : Set A)).Finite) :
    ∃ g : A → ℤ, (∀ p ∈ P, g p = f p) ∧
      (∀ p ∈ P, ∀ x, g (p*x) = g p + g x) ∧
      (∀ x b, b ∈ B → g (x*b) = g x) ∧
      ∃ D : ℤ, ∀ x, f x ≤ D + g x := by
  let m (x : A) := sSup ((fun b => f (x*b)) '' (B : Set A))
  have att (x) : ∃ b ∈ B, f (x*b) = m x :=
    Int.csSup_mem (s := ((fun b => f (x*b)) '' (B : Set A))) ⟨_,1,B.one_mem,rfl⟩ (hf x).bddAbove
  have le (x b) (h : b ∈ B) : f (x*b) ≤ m x := le_csSup (hf x).bddAbove ⟨b,h,rfl⟩
  have add (p) (h : p ∈ P) (x) : m (p*x) = f p + m x := by
    obtain ⟨a,ha,he⟩ := att (p*x)
    obtain ⟨b,hb,hb'⟩ := att x
    have h₁ := le x a ha
    have h₂ := le (p*x) b hb
    rw [mul_assoc,hp p h] at he h₂
    omega
  have ok (p) (h : p ∈ P) : m p - m 1 = f p := by
    have := add p h 1
    rw [mul_one] at this
    omega
  refine ⟨fun x => m x - m 1,ok,?_,?_,m 1,?_⟩
  · intro p h x
    dsimp only
    rw [add p h,ok p h]
    omega
  · intro x b h
    apply congrArg (fun t => t - m 1)
    obtain ⟨a,ha,he⟩ := att (x*b)
    obtain ⟨c,hc,hc'⟩ := att x
    have h₁ := le x _ (B.mul_mem h ha)
    have h₂ := le (x*b) _ (B.mul_mem (B.inv_mem h) hc)
    rw [mul_assoc] at he
    rw [mul_assoc,mul_inv_cancel_left] at h₂
    omega
  intro x
  have := le x 1 B.one_mem
  rw [mul_one] at this
  dsimp only
  omega

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {n : ℕ} {F A : Type} [Field F] [Group A]
variable (e : Fin n → ℤ) (k : Type) [Field k] [Finite k] [Algebra k F]
variable [AlgebraicCurve.IsCurveOver k F]

theorem bounded_reps (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (P Q : Subgroup A) (R : A →* Family F n)
    (hP : ∀ x, x ∈ P ↔ ∀ v, upper e (R x v).val)
    (hQ : ∀ q ∈ Q, ∃ T, R q = ratFamily T)
    (x : A) (hx : Almost (R x)) (L : ℤ)
    (S : Set A) (hs : S ⊆ Q) (hu : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ P → a = b) :
    {q | q ∈ S ∧ cost k e (R (q*x)) ≤ L}.Finite := by
  let U := {q | q ∈ S ∧ cost k e (R (q*x)) ≤ L}
  choose T hT using fun q : U => hQ q.val (hs q.property.1)
  let B := flags e '' {t : MatGroup n F | cost k e (ratFamily t * R x) ≤ L}
  have hf : B.Finite := flags_finite e k hg _ hx L
  let : Finite ↥B := hf
  have hb (q : U) : flags e (T q) ∈ B := by
    refine ⟨T q,?_,rfl⟩
    change cost k e (ratFamily (T q) * R x) ≤ L
    rw [← hT,← map_mul]
    exact q.property.2
  let f : U → B := fun q => ⟨_,hb q⟩
  apply Finite.of_injective f
  intro q u he
  have ht := flags_eq e (T q) (T u) (congrArg Subtype.val he)
  refine Subtype.ext (hu _ q.property.1 _ u.property.1 ((hP _).mpr fun v => ?_))
  rw [map_mul,map_inv,hT,hT]
  have hm : ratFamily (T q * (T u)⁻¹) = ratFamily (T q) * (ratFamily (T u))⁻¹ := by
    funext w
    exact (map_mul (atLocal w) _ _).trans (congrArg (fun z => atLocal w (T q) * z)
      (map_inv (atLocal w) (T u)))
  rw [← hm]
  exact (upper_rat e v _).mpr ht

theorem proper_cost (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (P Q B : Subgroup A) (R : A →* Family F n)
    (hi : ∀ x, Almost (R x))
    (hP : ∀ x, x ∈ P ↔ ∀ v, upper e (R x v).val)
    (hQ : ∀ q ∈ Q, ∃ T, R q = ratFamily T)
    (hB : ∀ x, ((fun a => cost k e (R (x*a))) '' (B : Set A)).Finite)
    (D : Place F → Fˣ → A → Prop)
    (hD : ∀ v s, ∃ t, D v s t ∧ t ∈ P ∧ R t = descending e v s) :
    ∃ f : A → ℤ, (∀ p ∈ P, ∀ x, f (p*x) = f p + f x) ∧
      (∀ p ∈ Q ⊓ P, f p = 0) ∧
      (∀ x a, a ∈ B → f (x*a) = f x) ∧
      (∀ x L (S : Set A), S ⊆ Q → (∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ P → a = b) →
        {q | q ∈ S ∧ f (q*x) ≤ L}.Finite) ∧
      ∀ x (v : Place F), ∃ s t, D v s t ∧ t ∈ P ∧
        ∀ q ∈ Q, q ∉ P → f (t*x) < f (q*t*x) := by
  have hp (p) (h : p ∈ P) (x) : cost k e (R (p*x)) = cost k e (R p) + cost k e (R x) := by
    rw [map_mul,cost_add e k _ _ ((hP _).mp h) (hi p) (hi x)]
  obtain ⟨f,hf,ha,hr,C,hC⟩ := normalize_cost P B (fun x => cost k e (R x)) hp hB
  refine ⟨f,ha,?_,hr,?_,?_⟩
  · intro p h
    obtain ⟨T,hT⟩ := hQ p h.1
    rw [hf p h.2,hT]
    apply cost_zero e k
    let w := (Scalar.curveEquiv k F).symm hg.1.some
    have hu := (hP p).mp h.2 w
    rw [hT] at hu
    exact (upper_rat e w T).mp hu
  · intro x L S hs hu
    apply (bounded_reps e k hg P Q R hP hQ x (hi x) (C+L) S hs hu).subset
    exact fun q h => ⟨h.1,(hC _).trans (add_le_add_right h.2 _)⟩
  intro x v
  obtain ⟨s,hs⟩ := escape e k v (R x) (hi x) (C+f x)
  obtain ⟨t,ht,htp,hrt⟩ := hD v s
  refine ⟨s,t,ht,htp,fun q hq hnp => ?_⟩
  obtain ⟨T,hT⟩ := hQ q hq
  have hn : ¬ upper e T.val := by
    intro h
    apply hnp
    apply (hP _).mpr
    rw [hT]
    exact fun w => (upper_rat e w T).mpr h
  have hu := hs T hn (hT ▸ hi q)
  have hb := hC (q*t*x)
  rw [map_mul,map_mul,hT,hrt] at hb
  rw [ha t htp,hf t htp,hrt]
  omega

end
end EisFlag
end

section
namespace EisFlag
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open SatakeData
open scoped Classical

variable {F : Type} [Field F] {n r : ℕ}
  {S : Set (MvPolynomial (MatrixSlot n) ℤ)}
  {G : Subgroup (MatGroup n (TMA.B F))}
  {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {σ : TMA.G F →* Equiv.Perm (Fin n)}
  {V : Place F → ValuationSubring (TMA.B F)}
  {L : ∀ v, Subgroup (MatGroup n (TMA.E (V v)))} {K : ∀ v, Subgroup (L v)}

set_option maxHeartbeats 1400000 in
/-- Integral, right-level-invariant proper height on the adelic flag variety.
At any prescribed place one can move far enough along the defining
cocharacter to isolate the identity coset as the unique minimum. -/
theorem geometry (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl : USieg.Local S σ V L)
    (hk : ∀ v, ∀ g : L v, g ∈ K v ↔ ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v))
    (hK : ∀ v, IsCompact (K v : Set (L v)))
    (Q : Subgroup (USieg.Ad K))
    (hQ : ∀ x, x ∈ Q ↔ ∃ y, RadA.desc σ y ∧
      ∀ v i j, (x v).val.val i j = TMA.coeV (V v) (y i j))
    (b : Lattice r) (hb : ∀ g i, grade w b (σ g i) = grade w b i) :
    let P := EisSat.fullPar K (grade w b)
    ∃ f : USieg.Ad K → ℤ, (∀ a ∈ P, ∀ x, f (a*x) = f a + f x) ∧
      (∀ a ∈ Q ⊓ P, f a = 0) ∧
      (∀ x (a : USieg.Ad K), (∀ v, a v ∈ K v) → f (x*a) = f x) ∧
      (∀ x M (Y : Set (USieg.Ad K)), Y ⊆ Q →
        (∀ a ∈ Y, ∀ d ∈ Y, a*d⁻¹ ∈ P → a = d) →
        {q | q ∈ Y ∧ f (q*x) ≤ M}.Finite) ∧
      ∀ x (v : Place F), ∃ s t, USieg.step w v s b t ∧ t ∈ P ∧
        ∀ q ∈ Q, q ∉ P → f (t*x) < f (q*t*x) := by
  intro P
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  obtain ⟨a,ha,hf,hs⟩ := Parameter.coordinate k F
  obtain ⟨v₀⟩ := Parameter.exists_place_of_coordinate k F a ha hf hs
  have := AlgebraicCurve.isCurveOver_of_transcendental ha hf hs
  have hg := genusFromParameter (Order.curve v₀ k) a ha hf hs
  obtain ⟨c,hc,hσ,hcs⟩ := SieD.basis p σ ho
  obtain ⟨R,hi,hR,hr⟩ := transport p hv hl hk hc hσ Q hQ
  have hrat (q) (h : q ∈ Q) : ∃ T, R q = ratFamily T := by
    obtain ⟨T,hT⟩ := hr q h
    exact ⟨T,funext hT⟩
  have hD (v : Place F) (s : Fˣ) :
      ∃ t : USieg.Ad K, USieg.step w v s b t ∧ t ∈ P ∧ R t = descending (grade w b) v s := by
    obtain ⟨t,ht⟩ := USieg.step_exists hG hm hl K v s b hb
    exact ⟨t,ht,step_par ht,step_position hv R hR hcs hb ht⟩
  exact proper_cost (grade w b) k hg P Q (box K) R hi (par_iff hv R hR hcs hb) hrat
    (box_finite hv R hR p hk hK k (grade w b)) (fun v s => USieg.step w v s b) hD

end
end EisFlag
end

section
namespace EisMod
noncomputable section
open SatakeData SatakeData.Cartan ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place pairing
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle EisFlag EisSat USieg
open scoped Classical
variable {n r : ℕ} {F : Type} [Field F]
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {u : Fin n → ℤ}
    {S : Set (MvPolynomial (Bi n) ℤ)}
    {G G₀ : Subgroup (TMA.U (Fin n) (TMA.B F))}
    {w : Fin n → Lattice r} {D D₀ : Finset (Lattice r × Lattice r)}
    {c h : Lattice r}

def twistHom {A : Type} [Group A] (z : ℂ) (hz : z ≠ 0) (d : A → ℤ)
    (hd : ∀ x y, d (x*y) = d x + d y) : A →* ℂ where
  toFun x := z ^ (-d x)
  map_one' := by
    have h := hd 1 1
    rw [one_mul] at h
    rw [show d 1 = 0 by omega,neg_zero,zpow_zero]
  map_mul' x y := by rw [hd,neg_add,zpow_add₀ hz]

set_option maxHeartbeats 1300000 in
theorem modulus (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hg : model G w D)
    (hr : ∀ a ∈ D, pairing a.1 h ≠ 0)
    (hp : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hc : ∀ g i, grade w c (σ g i) = grade w c i)
    (hd : Dominant D h c)
    (he : D₀ = D.filter (fun d => pairing d.1 c = 0))
    (hg₀ : ∀ g, g ∈ G₀ ↔ ICv.good S g) (hm₀ : model G₀ w D₀)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hl₀ : USieg.Local S σ V H)
    (hk₀ : ∀ v, Integral (K v) (TMA.O (V v))) :
    ∃ (δ : ∀ v, H v →* ℂ) (Δ : Ad K →* ℂ),
      (∀ v x, x ∈ K v → δ v x = 1) ∧
      (∀ a : Ad K, (∀ v, a v ∈ K v) → Δ a = 1) ∧
      (∀ a, rationalAd σ a → Δ a = 1) ∧
      (∀ v x, Δ (RestrictedProduct.mulSingle K v x) = δ v x) ∧
      ∀ v t, EisSat.unif (V v) t → ∀ x e, SatakeSection.Upper t w h x e →
        δ v x = EisSat.Q v ^ (-(∑ d ∈ pos D h \ pos D₀ h, pairing d.1 e)) := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  obtain ⟨a,ha,hf,hs⟩ := Parameter.coordinate k F
  obtain ⟨v₀⟩ := Parameter.exists_place_of_coordinate k F a ha hf hs
  have := AlgebraicCurve.isCurveOver_of_transcendental ha hf hs
  obtain ⟨N,hN,z,hz⟩ := gram_sum hg (out D c) (Finset.filter_subset _ _)
  let u := grade w z
  have hw : ∀ d ∈ D₀, pairing d.1 z = 0 := by
    intro d ha
    rw [he,Finset.mem_filter] at ha
    exact grade_central (c := c) hg hz d ha.1 ha.2
  have s : Stable σ u K := by
    refine ⟨fun g => grade_fixed (c := c) hg hz (σ g) (hp g) (hc g),?_,
      fun v x => ((hl₀ v _).mp x.property).2,hk₀,GroupModel.compact_localIntegers k⟩
    intro v x
    exact central_entries hg₀ hm₀ z hw (TMA.coeV (V v)) (((hl₀ v) _).mp x.property).1
  obtain ⟨z₀,hz₀,hz₀'⟩ := root_choice p hN
  refine ⟨fun v => twistHom z₀ hz₀ _ (charge_mul k hv s v),
    twistHom z₀ hz₀ _ (weight_mul k hv s),?_,?_,?_,?_,?_⟩
  · intro v x hx
    change z₀ ^ (-charge k hv u v x) = 1
    rw [charge_unit k hv s v x hx,neg_zero,zpow_zero]
  · intro x hx
    change z₀ ^ (-weight k hv u x) = 1
    rw [weight_unit k hv s x hx,neg_zero,zpow_zero]
  · intro x hx
    change z₀ ^ (-weight k hv u x) = 1
    rw [weight_rat k hv s v₀ x hx,neg_zero,zpow_zero]
  · intro v x
    change z₀ ^ (-weight k hv u (RestrictedProduct.mulSingle K v x)) = z₀ ^ (-charge k hv u v x)
    rw [weight_single k hv s]
  intro v t ht x e hx
  change z₀ ^ (-charge k hv u v x) = _
  have h₀ : (∑ i, grade w e i * u i) =
      N * ∑ d ∈ pos D h \ pos D₀ h, pairing d.1 e := by
    rw [he, pos,pos,← out_eq hg hr hd]
    exact hz e
  rw [charge_upper k hv s v ht hx,h₀,scale p hz₀']

end
end EisMod
end

section
namespace EisMod
open ResearchSupport.Defs.Ramanujan TMA RadA
open USieg EisSat
variable {n : ℕ} {F : Type} [Field F]
    {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}
    {G₀ : Subgroup (U (Fin n) (B F))}
    {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {V : Place F → ValuationSubring (B F)}
    {H : ∀ v, Subgroup (U (Fin n) (E (V v)))}
    {K : ∀ v, Subgroup (H v)}

theorem loc_source (V : ValuationSubring (B F)) (σ : TMA.G F →* Equiv.Perm (Fin n)) :
    source (fun _ => 1) σ (coeV V) =
      {x | ∃ y, desc σ y ∧ ∀ i j, x i j = coeV V (y i j)} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,(fix_eq _).mp hy,fun _ _ => rfl⟩
  rintro ⟨y,hy,he⟩
  exact ⟨y,(fix_eq _).mpr hy,Matrix.ext he⟩

theorem groups (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (σ : TMA.G F →* Equiv.Perm (Fin n)) (hg : ∀ g, g ∈ G₀ ↔ ICv.good S g)
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val) :
    ∃ (H : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup (H v)),
      USieg.Local S σ V H ∧ (∀ v, Integral (K v) (O (V v))) ∧
      (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) := by
  choose H hh using fun v => TMA.setup (fun _ => 1) σ v (V v) (hv v) (ZMod p) 1 S G₀ hg
  refine ⟨H,Kloc V H,?_,?_,fun v => (hh v).2.2⟩
  · intro v g
    rw [(hh v).1 g,inv_one]
    simp only [iso,Units.val_one,show (1 : U (Fin n) (E (V v))).inv = 1 by rfl,
      one_mul,mul_one,loc_source]
  exact fun v x => ⟨fun h i j => ⟨h.1 i j,h.2 i j⟩,
    fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩⟩

theorem compactLevel (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F]
    (hg : ∀ g, g ∈ G₀ ↔ ICv.good S g)
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (hl : USieg.Local S σ V H) (hk : ∀ v, Integral (K v) (O (V v))) :
    ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)) := by
  obtain ⟨H',K',hl',hk',h⟩ := groups p σ hg hv
  have e : H = H' := by
    funext v
    ext x
    rw [hl v x,hl' v x]
  subst H'
  have e : K = K' := by
    funext v
    ext x
    rw [hk v x,hk' v x]
  subst K'
  exact h

theorem discreteSubgroup {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (Q : Subgroup A) (S : Set A) (hS : IsOpen S) (h1 : 1 ∈ S)
    (hQ : ∀ q ∈ Q, q ∈ S → q = 1) : DiscreteTopology Q := by
  apply discreteTopology_of_isOpen_singleton_one
  have he : ({1} : Set Q) = Subtype.val ⁻¹' S := by
    ext q
    constructor
    · rintro (rfl : q = 1)
      exact h1
    exact fun hs => Subtype.ext (hQ q.val q.property hs)
  rw [he]
  exact hS.preimage continuous_subtype_val

theorem getQ (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (σ : TMA.G F →* Equiv.Perm (Fin n))
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (hk : ∀ v, Integral (K v) (O (V v)))
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) :
    ∃ Q : Subgroup (Ad K), (∀ x, x ∈ Q ↔ rationalAd σ x) ∧ DiscreteTopology Q := by
  have eK : K = Kloc V H := by
    funext v
    ext x
    rw [hk v x]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  subst K
  have hKo : ∀ v, IsOpen (Kloc V H v : Set (H v)) := fun v => (hK v).1
  let _ : Fact (∀ v, IsOpen (Kloc V H v : Set (H v))) := ⟨hKo⟩
  let _ : IsTopologicalGroup (A V H) := inferInstance
  refine ⟨ratSG V H σ, ratIff V H σ, ?_⟩
  obtain ⟨W,hw,h1,hw'⟩ := TMA.disc (fun _ => 1) σ (ZMod p) V hv (fun _ => 1)
    (Filter.Eventually.of_forall fun _ => ⟨TMA.rone _,TMA.rone _⟩) H hKo
  refine discreteSubgroup (ratSG V H σ) W hw h1 ?_
  rintro x ⟨y,hy,he⟩ hx
  refine hw' x hx ⟨y,hy,fun v => ?_⟩
  change (x v).val.val = (1 : M (Fin n) (E (V v))) * (coeV (V v)).mapMatrix y * 1
  rw [one_mul,mul_one]
  exact he v

end EisMod
end
