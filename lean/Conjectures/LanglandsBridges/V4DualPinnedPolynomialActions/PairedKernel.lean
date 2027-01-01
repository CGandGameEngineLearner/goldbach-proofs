import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.PairBase

namespace PinPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinKernel PinWord
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {B C : LAut r} {h : Xr r}
    {U V : Xr r → k → G} {b : Xr r → kˣ → G} {c : Xr r → Xr r}

structure Curve (w : Fin n → Xr r) (x : Xr r) (Y : k → G) : Prop where
  zero : Y 0 = 1
  add : ∀ s t, Y (s+t) = Y s * Y t
  poly : ∃ p, Along Y p
  scales : ∀ (t : Fin r → kˣ) (g : G), g.val.val = tor w t →
    Scales Y g (PinMatrix.ev t x).val

/-- No relations between roots of the same sign are required. -/
structure PairedFamily (w : Fin n → Xr r) (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r))
    (U V : Xr r → k → G) (b : Xr r → kˣ → G) (c : Xr r → Xr r) : Prop where
  pos : ∀ x ∈ Δ, Curve w x (U x)
  neg : ∀ x ∈ Δ, Curve w (-x) (V x)
  pair : ∀ x ∈ Δ, (x,c x) ∈ R
  coroot : ∀ x ∈ Δ, ∀ z, (b x z).val.val = tor w (fun i => z ^ c x i)
  exchange : ∀ x ∈ Δ, ∀ s t : k, ∀ z : kˣ, z.val = 1+s*t →
    U x s * V x t = V x (t/z.val) * b x z * U x (s/z.val)
  commute : ∀ x ∈ Δ, ∀ y ∈ Δ, x ≠ y → ∀ s t, Commute (U x s) (V y t)

lemma Curve.inv {x : Xr r} {Y : k → G} (hu : Curve w x Y) (a : k) :
    (Y a)⁻¹ = Y (-a) := by
  rw [inv_eq_iff_mul_eq_one,← hu.add,add_neg_cancel,hu.zero]

lemma comp_char (x : Xr r) (B : LAut r) (t : Fin r → kˣ) :
    PinMatrix.ev (pushT B⁻¹ t) (B x) = PinMatrix.ev t x := by
  unfold PinMatrix.ev
  rw [push_char,show B⁻¹ (B x) = x from B.symm_apply_apply x]

lemma cochar (x y : Xr r) (z : kˣ) :
    PinMatrix.ev (fun i => z ^ y i) x = z ^ PinCheck.dot x y := by
  unfold PinMatrix.ev PinCheck.dot
  simp_rw [← zpow_mul,mul_comm (y _)]
  exact PinMatrix.prod_zpow_sum _ _ _

lemma PairedFamily.paired [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (x : Xr r) (hx : x ∈ Δ) (z : kˣ) :
    (b x z,b (B x) z) ∈ pairedT G w B := by
  have hs' := hs x hx
  have hc : c (B x) = C (c x) := by
    have H := hg.2.2.2.2.2.2
    obtain ⟨_,h1,g,_,h3⟩ := (H _ _).mp (S.pair _ hs')
    obtain ⟨_,h2,f,_,h4⟩ := (H _ _).mp (hR _ _ (S.pair x hx))
    exact PinMatrix.coroot_unique hg.2.2.2.1 h1 h2 g f h3 h4
  refine ⟨fun i => z ^ c x i,S.coroot _ hx z,?_⟩
  change (b (B x) z).val.val = _
  rw [S.coroot _ hs' z,hc]
  apply congrArg Matrix.diagonal
  funext i
  apply congrArg Units.val
  change PinMatrix.ev (fun j => z ^ C (c x) j) (w i) =
    PinMatrix.ev (fun j => z ^ c x j) (B⁻¹ (w i))
  rw [cochar,cochar,← hBC (B⁻¹ (w i)) (c x),show B (B⁻¹ (w i)) = w i from B.apply_symm_apply _]

def pairCurves (Δ : Finset (Xr r)) (B : LAut r) (Y : Xr r → k → G) (i : ↥Δ) (a : k) :
    G × G := (Y i.val a,Y (B i.val) a)

def J (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r)) (B : LAut r)
    (U V : Xr r → k → G) : Subgroup (G × G) :=
  groupOf w B (pairCurves Δ B U) (pairCurves Δ B V)


lemma normalized {Y : Xr r → k → G} (f : Xr r → Xr r)
    (hf : ∀ x, f (B x) = B (f x))
    (hY : ∀ x ∈ Δ, Curve w (f x) (Y x)) (hs : ∀ x ∈ Δ, B x ∈ Δ)
    (d : G × G) (hd : d ∈ pairedT G w B) :
    ∀ u ∈ family (pairCurves Δ B Y), d*u*d⁻¹ ∈ family (pairCurves Δ B Y) := by
  obtain ⟨t,ht,ht'⟩ := hd
  rw [← push_tor] at ht'
  intro u hu
  refine Subgroup.closure_induction (k := values (pairCurves Δ B Y))
    (p := fun z _ => d*z*d⁻¹ ∈ family (pairCurves Δ B Y)) ?_ ?_ ?_ ?_ hu
  · rintro z ⟨i,a,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨i,(PinMatrix.ev t (f i.val)).val * a,?_⟩
    apply mul_inv_eq_iff_eq_mul.mpr
    apply Prod.ext
    · exact (hY _ i.property).scales t d.1 ht a
    · have H := (hY _ (hs i.val i.property)).scales (pushT B⁻¹ t) d.2 ht' a
      rw [hf,comp_char] at H
      exact H
  · simpa only [mul_one,mul_inv_cancel] using (family (pairCurves Δ B Y)).one_mem
  · intro x y _ _ hx hy
    simpa only [mul_assoc,inv_mul_cancel_left] using (family (pairCurves Δ B Y)).mul_mem hx hy
  · intro x _ hx
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using (family (pairCurves Δ B Y)).inv_mem hx

theorem PairedFamily.rules [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) :
    Rules (pairedT G w B) (pairCurves Δ B U) (pairCurves Δ B V) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i a
    exact Prod.ext ((S.pos _ i.property).inv a) ((S.pos _ (hs _ i.property)).inv a)
  · intro i a
    exact Prod.ext ((S.neg _ i.property).inv a) ((S.neg _ (hs _ i.property)).inv a)
  · intro d hd z hz
    have H := normalized id (fun _ => rfl) S.pos hs d⁻¹ ((pairedT G w B).inv_mem hd) z hz
    rwa [inv_inv] at H
  · exact normalized (fun x => -x) (fun x => (map_neg B x).symm) S.neg hs
  intro i a j
  by_cases hij : i = j
  · subst j
    refine ⟨a,?_⟩
    intro t ht
    let z := Units.mk0 (1+a*t) ht
    refine ⟨_,S.paired hg hBC hR hs i.val i.property z,pairCurves Δ B U i (a/z.val),
      Subgroup.subset_closure ⟨i,a/z.val,rfl⟩,?_⟩
    exact Prod.ext (S.exchange _ i.property a t z rfl)
      (S.exchange _ (hs _ i.property) a t z rfl)
  · refine ⟨0,?_⟩
    intro t _
    refine ⟨1,(pairedT G w B).one_mem,pairCurves Δ B U i a,
      Subgroup.subset_closure ⟨i,a,rfl⟩,?_⟩
    rw [zero_mul,add_zero,div_one,mul_one]
    have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    exact Prod.ext (S.commute _ i.property _ j.property hv a t).eq
      (S.commute _ (hs _ i.property) _ (hs _ j.property) (B.injective.ne hv) a t).eq


open Filter in
lemma contract [Infinite k] (f : k → k) (a m : ℤ) (ha : 0 < a) (hm : 0 ≤ m)
    (hf : ∃ p : Polynomial k, ∀ s, f s = p.eval s)
    (s : k) (hs : ∀ t : kˣ, f ((t ^ a).val * s) * (t ^ m).val = f s) :
    f s = f 0 * (0 : k)^m.toNat := by
  obtain ⟨p,hp⟩ := hf
  let q : Polynomial k := (p.comp (Polynomial.X ^ a.toNat * Polynomial.C s)) * Polynomial.X ^ m.toNat
  have he : ∀ᶠ z : k in cofinite, q.eval z = (Polynomial.C (f s)).eval z := by
    filter_upwards [eventually_cofinite_ne (0 : k)] with z hz
    have H := hs (Units.mk0 z hz)
    have ha' : ((Units.mk0 z hz)^a).val = z^a.toNat := by
      rw [← Int.toNat_of_nonneg ha.le,zpow_natCast,Units.val_pow_eq_pow_val]
      simp [max_eq_left ha.le]
    have hm' : ((Units.mk0 z hz)^m).val = z^m.toNat := by
      rw [← Int.toNat_of_nonneg hm,zpow_natCast,Units.val_pow_eq_pow_val]
      simp [max_eq_left hm]
    rw [ha',hm',hp] at H
    simpa only [q,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C] using H
  have eq := Polynomial.eq_of_infinite_eval_eq q (Polynomial.C (f s))
    (frequently_cofinite_iff_infinite.mp he.frequently)
  have hl : q.eval 0 = f s := by rw [eq,Polynomial.eval_C]
  have hn : a.toNat ≠ 0 := by omega
  rw [hp 0]
  simpa only [q,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,zero_pow hn,zero_mul] using hl.symm

lemma Curve.lower [IsAlgClosed k] {x : Xr r} {Y : k → G} (hu : Curve w x Y)
    (hg : Model G w R) (h : Xr r) (hx : 0 < PinCheck.dot x h) (s : k) :
    Lower (height w h) (Y s).val.val := by
  intro i j hij
  let f : k → k := fun t => (Y t).val.val i j
  have h0 : f 0 = if i = j then 1 else 0 := by
    dsimp [f]
    rw [hu.zero]
    exact Matrix.one_apply
  have he (z : kˣ) : f ((z ^ PinCheck.dot x h).val * s) *
      (z ^ (height w h j - height w h i)).val = f s := by
    let t := fun a => z ^ h a
    obtain ⟨g,hg',ht⟩ := hg.2.2.2.2.1 t
    have hz := hu.scales t ⟨g,hg'⟩ ht s
    have hq : g.val * (Y s).val.val = (Y ((PinMatrix.ev t x).val*s)).val.val * g.val :=
      congrArg (fun u : G => u.val.val) hz
    rw [ht] at hq
    have H := congrArg (fun M : Sq k n => M i j) hq
    simp only [tor,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
    change ((PinMatrix.ev t (w i)).val * f s) =
        f ((PinMatrix.ev t x).val*s) * (PinMatrix.ev t (w j)).val at H
    unfold t at H
    rw [cochar,cochar,cochar] at H
    change (z ^ height w h i).val * f s =
      f ((z ^ PinCheck.dot x h).val*s) * (z ^ height w h j).val at H
    apply mul_right_cancel₀ (Units.ne_zero (z ^ height w h i))
    rw [mul_assoc,← Units.val_mul,← zpow_add,sub_add_cancel,← H,mul_comm]
  have H := contract f _ _ hx (sub_nonneg.mpr hij) (along_poly hu.poly i j) s he
  change f s = _
  rw [H,h0]
  by_cases hi : i = j
  · subst j
    simp
  · simp [hi]

lemma height_neg (w : Fin n → Xr r) (h : Xr r) :
    height w (-h) = -height w h := by
  funext i
  simp [height,Finset.sum_neg_distrib]

lemma Curve.upper [IsAlgClosed k] {x : Xr r} {Y : k → G} (hu : Curve w x Y)
    (hg : Model G w R) (h : Xr r) (hx : 0 < PinCheck.dot x h) (s : k) :
    Upper (height w (-h)) (Y s).val.val := by
  rw [height_neg]
  intro i j hij
  exact hu.lower hg h hx s i j (neg_le_neg_iff.mp hij)


/-- Paired root words have unipotent kernel. There is no projection-surjectivity
assumption, no matrix triangularity or extra regularity premise. -/
theorem PairedFamily.unipotent [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (h : Xr r) (hpos : ∀ x ∈ Δ, 0 < PinCheck.dot x h) :
    ∀ y : G, (1,y) ∈ J G w Δ B U V → (y.val.val - 1)^n = 0 := by
  have hneg (x) (hx : x ∈ Δ) : 0 < PinCheck.dot (-x) (-h) := by
    simpa only [PinCheck.dot,Pi.neg_apply,neg_mul_neg] using hpos x hx
  refine PinPair.unipotent hg (-h) (S.rules hg hBC hR hs) ?_ ?_ ?_
  · intro i a
    exact ⟨(S.neg _ i.property).lower hg _ (hneg _ i.property) a,
      (S.neg _ (hs _ i.property)).lower hg _ (hneg _ (hs _ i.property)) a⟩
  · intro i a
    exact ⟨(S.pos _ i.property).upper hg _ (hpos _ i.property) a,
      (S.pos _ (hs _ i.property)).upper hg _ (hpos _ (hs _ i.property)) a⟩
  · intro i
    exact ⟨(S.neg _ i.property).poly,(S.neg _ (hs _ i.property)).poly⟩

/-- If the second projection contains a nonempty principal open then this kernel
is normal in G. Model's no-normal-unipotent assumption eliminates it. -/
theorem PairedFamily.trivial [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (h : Xr r) (hpos : ∀ x ∈ Δ, 0 < PinCheck.dot x h)
    (ht : ∃ t : MP k n, (PinnedPatch.principal G t).Nonempty ∧
      ∀ y ∈ PinnedPatch.principal G t, ∃ x, (x,y) ∈ J G w Δ B U V) :
    PinGraph.fiber (J G w Δ B U V) = ⊥ :=
  PinGraph.fiber_trivial hg _ ht (S.unipotent hg hBC hR hs h hpos)


end
end PinPair
