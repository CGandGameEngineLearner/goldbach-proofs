import Mathlib
import Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa.Rational
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift

/- Cartan and Iwasawa decompositions over the specified unramified
local matrix group. The two-sided minor argument works over the series field.
Comparison of all minors after reduction detects the Weyl orbit. Frobenius
preserves the maximizing score, so the dominant representative descends.
The final valuation argument uses all elements of the decomposition group.
The integral equations, Weyl actions and flag lemmas are from the registered
LanglandsBridges modules imported here and in the auxiliary files. -/

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q H : Subgroup (M E n)ˣ} {C : Subgroup H}
  {O : ValuationSubring E} {σ : Equiv.Perm (Fin n)} {θ : E →+* E}
  {W : PowerSeries K →+* E} {h e : Lattice r} {t : Eˣ}

def CartanAt {H : Subgroup (M E n)ˣ} (C : Subgroup H) (w : Fin n → Lattice r)
    (t : Eˣ) (x : H) (e : Lattice r) :=
  ∃ a : H, a.val = diagUnit w e t ∧ x ∈ DoubleCoset.doubleCoset a C C

lemma local_compact (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    {a : H} (ha : a ∈ C) : a.val ∈ geoK Q (Subfield.closure (Set.range W)) O := by
  obtain ⟨hga,ha',_⟩ := (hh _).mp a.property
  exact ⟨(hq _).mpr hga,ha',(hc _).mp ha⟩

lemma to_compact (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    {a : (M E n)ˣ} (ha : a ∈ geoK Q (Subfield.closure (Set.range W)) O)
    (hf : twistMap σ θ a = a) : ∃ b ∈ C, b.val = a :=
  ⟨⟨a,(hh _).mpr ⟨(hq _).mp ha.1,ha.2.1,hf⟩⟩,(hc _).mpr ha.2.2,rfl⟩

lemma geometric_of_local (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    {x : H} (ha : CartanAt C w t x e) :
    Dbl (geoK Q (Subfield.closure (Set.range W)) O) x.val (diagUnit w e t) := by
  obtain ⟨a,ea,hx⟩ := ha
  obtain ⟨l,hl,u,hu,he⟩ := DoubleCoset.mem_doubleCoset.mp hx
  refine ⟨_,local_compact hq hh hc hl,_,local_compact hq hh hc hu,?_⟩
  rw [←ea,he]
  rfl

lemma local_of_rational (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    {x : H} (hd : diagUnit w e t ∈ H)
    (ha : IsRationalDbl (geoK Q (Subfield.closure (Set.range W)) O)
      (twistMap σ θ) x.val (diagUnit w e t)) : CartanAt C w t x e := by
  obtain ⟨l,hl,u,hu,hfl,hfu,he⟩ := ha
  obtain ⟨p,hp,ep⟩ := to_compact hq hh hc hl hfl
  obtain ⟨q,hq',eq⟩ := to_compact hq hh hc hu hfu
  refine ⟨⟨_,hd⟩,rfl,DoubleCoset.mem_doubleCoset.mpr ⟨p,hp,q,hq',?_⟩⟩
  apply Subtype.ext
  change x.val = p.val * diagUnit w e t * q.val
  rw [ep,eq,he]

lemma cover_of_rational (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    {x : H} (hi : ∃ e : Lattice r, ∃ l ∈ geoK Q (Subfield.closure (Set.range W)) O,
      twistMap σ θ l = l ∧ Tri (grade w h) (fun i => t.val ^ grade w e i) (x.val*l⁻¹).val) :
    ∃ (b : H) (e : Lattice r), TopShape w h t.val b e ∧ ∃ k ∈ C, x = b*k := by
  obtain ⟨e,l,hl,hf,he⟩ := hi
  obtain ⟨k,hk,rfl⟩ := to_compact hq hh hc hl hf
  exact ⟨x*k⁻¹,e,he,k,hk,(inv_mul_cancel_right _ _).symm⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {H : Subgroup (M E n)ˣ} {C : Subgroup H} {t : Eˣ}
    {σ : Equiv.Perm (Fin n)} {h e : Lattice r}

def LocalAnswer (C : Subgroup H) (w : Fin n → Lattice r)
    (D : Finset (Lattice r × Lattice r)) (h : Lattice r) (t : Eˣ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ e, StableDegree w σ e → diagUnit w e t ∈ H) ∧
  (∀ x : H, ∃! e, (StableDegree w σ e ∧ Dominant D h e) ∧ CartanAt C w t x e) ∧
  (∀ x : H, ∃! e, ∃ b : H, TopShape w h t.val b e ∧ ∃ k ∈ C, x = b*k) ∧
  ∀ v : Lattice r → ℂ, ∃! φ : H → ℂ, ∀ b e, TopShape w h t.val b e →
    ∀ k ∈ C, φ (b*k) = v e

lemma tor_shape {x : H} (he : x.val = diagUnit w e t) (h : Lattice r) :
    TopShape w h t.val x e := by
  intro i j _
  rw [he,diag_val,Matrix.diagonal_apply]

theorem finish_local (a : LocalAnswer C w D h t σ) (invariant : Lattice r → Prop)
    (hs : ∀ e, invariant e → StableDegree w σ e)
    (hfix : ∀ (x : H) e, TopShape w h t.val x e → invariant e) :
    (∀ e : Lattice r, invariant e → ∃ x : H, x.val.val = tor w (fun i => t ^ e i)) ∧
    (∀ x : H, ∃! e : Lattice r, (invariant e ∧ ∀ d ∈ PosRoots D h, 0 ≤ pairing d.1 e) ∧
      ∃ y : H, y.val.val = tor w (fun i => t ^ e i) ∧ x ∈ DoubleCoset.doubleCoset y C C) ∧
    (∀ x : H, ∃! e, ∃ b : H, TopShape w h t.val b e ∧ ∃ k ∈ C, x = b*k) ∧
    ∀ v : Lattice r → ℂ, ∃! φ : H → ℂ, ∀ b e, TopShape w h t.val b e →
      ∀ k ∈ C, φ (b*k) = v e := by
  refine ⟨fun e he => ⟨⟨_,a.1 e (hs e he)⟩,(tor_pow w t e).symm⟩,
    ?_,a.2.2.1,a.2.2.2⟩
  intro x
  obtain ⟨b,⟨⟨_,hb⟩,y,hy,hx⟩,hu⟩ := a.2.1 x
  refine ⟨b,⟨⟨hfix _ _ (tor_shape hy h),?_⟩,y,?_,hx⟩,?_⟩
  · intro d hd
    exact hb d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  · rw [hy,tor_pow,diagUnit_val]
  rintro e ⟨⟨he,hp⟩,z,hz,hx'⟩
  refine hu e ⟨⟨hs e he,fun d hd hpos => hp _ (Finset.mem_filter.mpr ⟨hd,hpos⟩)⟩,
    z,Units.ext ?_,hx'⟩
  rw [hz,tor_pow,diagUnit_val]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q : Subgroup (M E n)ˣ} {A : Subfield E} {O : ValuationSubring E} {a e : Lattice r}

lemma reduce_geoK (α : K →+* B) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    {x : (M E n)ˣ} (hx : x ∈ geoK Q (Subfield.closure (Set.range W)) O) :
    ∃ X : (M B n)ˣ, ICv.good S X ∧
      ∀ (s : Finset (Fin n)) (j : ↥s → Fin n),
        (x.val.submatrix Subtype.val j).det⁻¹ ∈ O →
        (x.val.submatrix Subtype.val j).det ≠ 0 →
        (X.val.submatrix Subtype.val j).det ≠ 0 := by
  obtain ⟨Y,hy,hg⟩ := lift_integral O W hi hO x ((hq _).mp hx.1) hx.2.1 hx.2.1.inv hx.2.2
  let φ := α.comp PowerSeries.constantCoeff
  refine ⟨ICv.mp φ Y,ICv.go φ hg,?_⟩
  intro s j hu hn
  have hv : Y.val.map W = x.val := congrArg Units.val hy
  let d := (Y.val.submatrix Subtype.val j).det
  have he : W d = (x.val.submatrix Subtype.val j).det := by
    unfold d
    rw [RingHom.map_det_submatrix,hv]
  have hne : φ d ≠ 0 := by
    intro hz
    have hz' : PowerSeries.constantCoeff d = 0 := α.injective (hz.trans (map_zero α).symm)
    have h := (series_constant_zero O W hi hO d).mp hz'
    rw [he] at h
    exact h.elim hn (fun h => h hu)
  unfold d at hne
  rw [RingHom.map_det_submatrix] at hne
  exact hne

lemma diagonal_bound {t : Eˣ} (ht' : t.val⁻¹ ∉ O) (hto : t.val ∈ O)
    (v : Fin n → ℤ) {x y : (M E n)ˣ} (hx : IsIntMat O x) (hy : IsIntMat O y)
    (he : diagUnit w a t = x * diagUnit w e t * y) :
    (∑ i, grade w a i ^ 2) ≤ (∑ i, grade w e i ^ 2) ∧
    ((∑ i, grade w a i ^ 2) = (∑ i, grade w e i ^ 2) →
      ∃ π : Equiv.Perm (Fin n), ∀ i, grade w a i = grade w e (π i)) := by
  refine dominance O.toSubring t.val t.ne_zero ht' hto (grade w e) (grade w a) v
    (diagUnit w a t).val x y (fun i j => (hx i j).1) (fun i j => (hx i j).2)
    (fun i j => (hy i j).1) (fun i j => (hy i j).2) ?_ ?_
  · rw [he,Units.val_mul,Units.val_mul,diag_val]
  intro i j _
  rw [diag_val,Matrix.diagonal_apply]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q : Subgroup (M E n)ˣ} {A : Subfield E} {O : ValuationSubring E}
    {h a e : Lattice r} [IsAlgClosed B]

theorem orbit_of_dbl (α : K →+* B) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {t : Eˣ} (ht' : t.val⁻¹ ∉ O) (hto : t.val ∈ O)
    (hd : Dbl (geoK Q (Subfield.closure (Set.range W)) O)
      (diagUnit w a t) (diagUnit w e t)) :
    ∃ σ : ModelW G, grade w a = grade w e ∘ WY.coord σ := by
  obtain ⟨p,hp,q,hq',hf⟩ := hd.symm
  obtain ⟨x,hx,y,hy,he⟩ := hd
  have hle := (diagonal_bound ht' hto (grade w h) hp.2.2 hq'.2.2 hf).1
  obtain ⟨hle',hm⟩ := diagonal_bound ht' hto (grade w h) hx.2.2 hy.2.2 he
  have hperm := hm (le_antisymm hle' hle)
  obtain ⟨X,hX,hred⟩ := reduce_geoK α W hi hO hq hx
  have hfix : twistMap 1 (RingHom.id B) X = X := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have hcut : ∀ c : ℤ, ∃ f : ↥(lowSet (grade w a) c) → Fin n,
      (∀ i, grade w e (f i) ≤ c) ∧ (X.val.submatrix Subtype.val f).det ≠ 0 := by
    intro c
    have htri : ∀ i j, grade w h i ≤ grade w h j →
        (diagUnit w a t).val i j = if i = j then t.val ^ grade w a i else 0 :=
      fun i j _ => by rw [diag_val,Matrix.diagonal_apply]
    obtain ⟨j,_,hj,hu,hn⟩ := cut_minor O t.val t.ne_zero ht' hto (grade w e) (grade w a)
      (grade w h) (diagUnit w a t).val x y (fun i j => (hx.2.2 i j).1)
      (fun i j => (hy.2.2 i j).1) (by rw [he,Units.val_mul,Units.val_mul,diag_val])
      htri hperm c
    exact ⟨j,hj,hred _ _ hu hn⟩
  obtain ⟨z,hz,hn,_,hr'⟩ := Reverse.witness (e:=e) (a:=a) (σ:=1) hG hr
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ((hg _).mpr hX) _ hfix hperm hcut
  exact orbit_of_rel hG hz hn hr'

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q : Subgroup (M E n)ˣ} {O : ValuationSubring E}
    {h a e : Lattice r} [IsAlgClosed B] [IsAlgClosed K]

theorem invariant_of_dbl (α : K →+* B) (j : B →+* E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hv : StableDegree w σ h) {t : Eˣ} (ht' : t.val⁻¹ ∉ O)
    (hto : t.val ∈ O) (htf : θ t.val = t.val)
    {x : (M E n)ˣ} (hf : twistMap σ θ x = x)
    (he : Dominant D h e)
    (hd : Dbl (geoK Q (Subfield.closure (Set.range W)) O) x (diagUnit w e t)) :
    StableDegree w σ e := by
  obtain ⟨a,ha⟩ := permutation_grade hG σ hs e
  have he' := hd.map (twistMap σ θ) (geoK_stable j W hO hg hq σ θ f hs hw)
  rw [hf,twist_diag σ θ htf ha] at he'
  exact dominant_fixed hG hr he σ hv ha
    (orbit_of_dbl α W hi hO hg hq hG hr ht' hto (he'.symm.trans hd))

lemma stable_diag {σ : Equiv.Perm (Fin n)} {θ : E →+* E}
    {t : Eˣ} (ht : θ t.val = t.val) (he : StableDegree w σ e) :
    twistMap σ θ (diagUnit w e t) = diagUnit w e t := by
  apply twist_diag σ θ ht
  funext i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he (σ.symm i)

theorem unique_of_dbl (α : K →+* B) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {t : Eˣ} (ht' : t.val⁻¹ ∉ O) (hto : t.val ∈ O)
    {x : (M E n)ˣ} (ha : Dominant D h a) (he : Dominant D h e)
    (hda : Dbl (geoK Q (Subfield.closure (Set.range W)) O) x (diagUnit w a t))
    (hde : Dbl (geoK Q (Subfield.closure (Set.range W)) O) x (diagUnit w e t)) :
    a = e :=
  dominant_unique hG hr ha he
    (orbit_of_dbl α W hi hO hg hq hG hr ht' hto (hda.symm.trans hde))

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q : Subgroup (M E n)ˣ} {O : ValuationSubring E}
    {h a e : Lattice r} [IsAlgClosed B] [IsAlgClosed K]

theorem rational_cartan (α : K →+* B) (j : B →+* E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z)) (hv : StableDegree w σ h)
    {t : Eˣ} (ht : t.val ∈ Subfield.closure (Set.range W))
    (ht' : t.val⁻¹ ∉ O) (hto : t.val ∈ O) (htf : θ t.val = t.val)
    (h1 : W PowerSeries.X / t.val ∈ O) (h2 : t.val / W PowerSeries.X ∈ O)
    (solve : SeriesSolver σ f)
    (hp : ∀ b : Lattice r, ∀ m l, vanish (parabolic Y (grade w b)) (m*l) →
      vanish (parabolic Y (grade w b)) m ∨ vanish (parabolic Y (grade w b)) l)
    {x : (M E n)ˣ} (hx : x ∈ Q) (hx' : Over (Subfield.closure (Set.range W)) x)
    (hf : twistMap σ θ x = x) :
    ∃ e, StableDegree w σ e ∧ Dominant D h e ∧
      IsRationalDbl (geoK Q (Subfield.closure (Set.range W)) O)
        (twistMap σ θ) x (diagUnit w e t) := by
  obtain ⟨e,he,hd⟩ := geometric_cartan α j W hi hO hg hy hq hG hr ht h1 h2 hx hx'
  have he' := invariant_of_dbl α j W hi hO hg hq hG hr σ θ f hs hw hv ht' hto htf hf he hd
  refine ⟨e,he',he,rationalize _ _ (geoK_stable j W hO hg hq σ θ f hs hw)
    hf (stable_diag htf he') hd ?_⟩
  have hy' := descend_stable α hg hy σ hs
  have hdq := (hq _).mpr (hG.diagUnit_good S hg j e t)
  have hn : StableDegree w σ (-e) := by
    intro i
    rw [grade_opposite,Pi.neg_apply,Pi.neg_apply,he' i]
  intro d hd' hd''
  have hj := (joint_geoK (O:=O) hq ht hdq d).mpr ⟨hd',hd''⟩
  obtain ⟨a,ha,ea⟩ := intersection_lang_of_solver O W hi hO t.ne_zero h1 h2
    (grade w (-e)) σ θ f solve hw hn hy hy' (hp (-e)) d hj
  have hh := (joint_geoK (O:=O) hq ht hdq a).mp ha
  exact ⟨a,hh.1,hh.2,ea⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [IsAlgClosed K] [IsAlgClosed B] {h : Lattice r} {q : ℕ}

lemma get_ratios (W : PowerSeries K →+* E) (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z)) (hi : Function.Injective W)
    (F : Subfield E) (O : ValuationSubring E)
    (hF : ∀ x : E, x ∈ F ↔ x ∈ Subfield.closure (Set.range W) ∧ θ x = x)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (t : Fˣ) (hu : HasParameter F O.toSubring t) :
    let s := upUnit F t
    s.val ∈ O ∧ s.val⁻¹ ∉ O ∧ W PowerSeries.X / s.val ∈ O ∧ s.val / W PowerSeries.X ∈ O := by
  let s := upUnit F t
  have hto : s.val ∈ O := ((hu t.val).mpr ⟨1,O.toSubring.one_mem,(mul_one _).symm⟩).1
  have hn : s.val⁻¹ ∉ O := (((hu t.val).mpr
    ⟨1,O.toSubring.one_mem,(mul_one _).symm⟩).2.resolve_left s.ne_zero)
  refine ⟨hto,hn,uniform_ratios O W hi hO θ f hw s.ne_zero
    ((hF _).mp t.val.property).1 hto hn ?_⟩
  intro x hx hf ho hi'
  obtain ⟨y,hy,he⟩ := (hu ⟨x,(hF _).mpr ⟨hx,hf⟩⟩).mp ⟨ho,Or.inr hi'⟩
  exact ⟨y.val,hy,congrArg Subtype.val he⟩

theorem from_models (α : K →+* B) (j : B →+* E)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hv : StableDegree w σ h) (hq : 1 < q) (hf : ∀ z, f z = z ^ q)
    (W : PowerSeries K →+* E) (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hi : Function.Injective W) (F : Subfield E) (O : ValuationSubring E)
    (hF : ∀ x : E, x ∈ F ↔ x ∈ Subfield.closure (Set.range W) ∧ θ x = x)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (H : Subgroup (M E n)ˣ) (C : Subgroup H)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    (t : Fˣ) (ht : Digits F O.toSubring t q) (hu : HasParameter F O.toSubring t)
    (solve : SeriesSolver σ f) (csolve : ConstantSolver σ f)
    (hp : ∀ b : Lattice r, ∀ m l, vanish (parabolic Y (grade w b)) (m*l) →
      vanish (parabolic Y (grade w b)) m ∨ vanish (parabolic Y (grade w b)) l) :
    LocalAnswer C w D h (upUnit F t) σ := by
  letI := j.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE j S G hg
  let c := W.comp PowerSeries.C
  obtain ⟨hmin,hmax⟩ := lang_ring W c θ f q hq hf (fun _ => rfl) hw hi
  have cst : ∀ z, θ (c z) = c (f z) := by
    intro z
    rw [show c z = W (PowerSeries.C z) from rfl,hw,PowerSeries.map_C]
    rfl
  let P : PlaceData K E n :=
    { ρ := c, f := f, g := θ, σ := σ, const := cst
      A := (Subfield.closure (Set.range W)).toSubring, O := O.toSubring, F := F
      fixed := hF, fieldLang := hmax, ringLang := hO.symm ▸ hmin
      S := S, Q := Q, good := hQ
      stable := fun x he => (hQ _).mpr (twist_good S hg j σ hs θ x ((hQ _).mp he))
      H := H, C := C, local_mem := hh, compact_mem := hc }
  have hd : P.Diagonals w := P.diagonals hG hg j
  obtain ⟨ho,hn,h1,h2⟩ := get_ratios W θ f hw hi F O hF hO t hu
  let s := upUnit F t
  have hst : s.val ∈ Subfield.closure (Set.range W) ∧ θ s.val = s.val :=
    (hF _).mp t.val.property
  have hdiag : ∀ e, StableDegree w σ e → diagUnit w e s ∈ H :=
    fun e he => hd ⟨e,he⟩ t
  have cover : P.Cover w h t := by
    intro x
    obtain ⟨h0,hx,hfx⟩ := (hh _).mp x.property
    exact cover_of_rational hQ hh hc (t:=s) (x:=x) (w:=w) (h:=h)
      (rational_iwasawa α j W hi hO hg hy hQ hG hr σ θ f hs hw hv
        (t:=s) hst.1 hst.2 h1 h2 csolve (hp h) ((hQ _).mpr h0) hx hfx)
  refine ⟨hdiag,?_,shape_unique P hd hG ht (parameter_inv hu) cover,
    norm_unique P hd hG ht (parameter_inv hu) cover⟩
  intro x
  obtain ⟨h0,hx,hfx⟩ := (hh _).mp x.property
  obtain ⟨e,he,he',hdb⟩ := rational_cartan α j W hi hO hg hy hQ hG hr σ θ f hs hw hv
    (t:=s) hst.1 hn ho hst.2 h1 h2 solve hp ((hQ _).mpr h0) hx hfx
  have hm := local_of_rational hQ hh hc (hdiag e he) (x:=x) hdb
  refine ⟨e,⟨⟨he,he'⟩,hm⟩,?_⟩
  rintro a ⟨⟨_,ha⟩,hu'⟩
  exact unique_of_dbl α W hi hO hg hQ hG hr (t:=s) hn ho ha he'
    (geometric_of_local hQ hh hc hu') (geometric_of_local hQ hh hc hm)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable [IsAlgClosed K] [IsAlgClosed B] {h : Lattice r} {q : ℕ}

theorem supplied_covers (α : K →+* B) (j : B →+* E)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hv : StableDegree w σ h) (p m : ℕ) [ExpChar K p] (hcard : q = p^m) (hq : 1 < p^m)
    (W : PowerSeries K →+* E)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map (iterateFrobenius K p m) z))
    (hi : Function.Injective W) (F : Subfield E) (O : ValuationSubring E)
    (hF : ∀ x : E, x ∈ F ↔ x ∈ Subfield.closure (Set.range W) ∧ θ x = x)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (H : Subgroup (M E n)ˣ) (C : Subgroup H)
    (hh : LocalCriterion S H σ θ W) (hc : IsCompactGroup C O.toSubring)
    (t : Fˣ) (ht : Digits F O.toSubring t q) (hu : HasParameter F O.toSubring t) :
    LocalAnswer C w D h (upUnit F t) σ := by
  let Y := G.comap (ICv.mp α)
  have hy : ∀ x, x ∈ Y ↔ ICv.good S x := fun x =>
    (hg _).trans (reflect_good α α.injective x)
  exact from_models α j hg hy hG hr σ θ (iterateFrobenius K p m) hs hv
    (lt_of_lt_of_eq hq hcard.symm) (fun z => by rw [iterateFrobenius_def,←hcard])
    W hw hi F O hF hO H C hh hc t ht hu (series_solver σ p m hq)
    (constant_solver σ p m hq) (descend_parabolic_prime α hG hg hy)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Frozen
open Filter Topology

variable {E B : Type} [Field E] [Field B] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

lemma continuous_series {R : Type} [TopologicalSpace R] [DiscreteTopology R] (c : R → B)
    (W : PowerSeries B →+* E)
    (hw : ∀ z, W z ∈ (Valued.v (R:=E)).valuationSubring)
    (ht : Tendsto (fun j : ℕ => W PowerSeries.X ^ j) atTop (𝓝 0)) :
    Continuous (fun x : ℕ → R => W (PowerSeries.mk fun i => c (x i))) := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := fun y : ℕ → R => PowerSeries.mk (fun i => c (y i))
  change Tendsto (fun y => W (a y)) (𝓝 x) (𝓝 (W (a x)))
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at ht
  obtain ⟨N,hN⟩ := (ht γ trivial).exists
  change Valued.v.restrict (W PowerSeries.X ^ N) < γ.val at hN
  have hf : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, y i.val = x i.val := by
    apply Filter.eventually_all.mpr
    intro i
    have he : Continuous (fun y : ℕ → R => y i.val) := continuous_apply _
    have hm : ({x i.val} : Set R) ∈ 𝓝 (x i.val) :=
      (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
    exact he.continuousAt (x:=x) hm
  refine Filter.mem_of_superset hf ?_
  intro y hy
  have hd : PowerSeries.X ^ N ∣ a y - a x := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    have eq : y i = x i := hy ⟨i,hi⟩
    rw [map_sub]
    simp only [a,PowerSeries.coeff_mk,eq,sub_self]
  obtain ⟨z,hz⟩ := hd
  apply hγ
  change Valued.v.restrict (W (a y) - W (a x)) < γ.val
  apply lt_of_le_of_lt _ hN
  rw [Valuation.restrict_le_iff,←map_sub,hz,map_mul,map_pow,map_mul]
  exact mul_le_of_le_one_right zero_le (hw z)

def finite_series (W : PowerSeries B →+* E) (T : Set B) : Set E :=
  {z | ∃ u : PowerSeries B, W u = z ∧ ∀ i, PowerSeries.coeff i u ∈ T}

lemma compact_series (W : PowerSeries B →+* E)
    (hw : ∀ z, W z ∈ (Valued.v (R:=E)).valuationSubring)
    (ht : Tendsto (fun j : ℕ => W PowerSeries.X ^ j) atTop (𝓝 0))
    {T : Set B} (hf : T.Finite) : IsCompact (finite_series W T) := by
  letI : Finite T := hf
  letI : TopologicalSpace T := ⊥
  letI : DiscreteTopology T := ⟨rfl⟩
  let f := fun x : ℕ → T => W (PowerSeries.mk fun i => (x i).val)
  have he : finite_series W T = Set.range f := by
    ext z
    constructor
    · rintro ⟨u,rfl,h⟩
      refine ⟨fun i => ⟨PowerSeries.coeff i u,h i⟩,?_⟩
      apply congrArg W
      ext i
      rw [PowerSeries.coeff_mk]
    · rintro ⟨x,rfl⟩
      refine ⟨PowerSeries.mk (fun i => (x i).val),rfl,?_⟩
      intro i
      rw [PowerSeries.coeff_mk]
      exact (x i).property
  rw [he]
  exact isCompact_range (continuous_series (fun t : T => t.val) W hw ht)

lemma finite_coefficients (B : Type) [Field B] {q : ℕ} (hq : 1 < q) :
    Set.Finite {z : B | z ^ q = z} := by
  have hp : ((Polynomial.X : Polynomial B) ^ q - Polynomial.X) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hq
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro x hx
  change x ^ q = x at hx
  simp [Polynomial.IsRoot,hx]

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open LiuWeyl.WY MulOpposite

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {n : ℕ} {H : Subgroup (M E n)ˣ} {K : Subgroup H}

lemma continuous_eqn (p : MvPolynomial (Bi n) ℤ) :
    Continuous (fun x : (M E n)ˣ => ICv.ev x p) := by
  have co (i : Bi n) : Continuous (fun x : (M E n)ˣ => ICv.coord x i) := by
    rcases i with ⟨_|_,i,j⟩
    · exact Units.continuous_coe_inv.matrix_elem i j
    · exact Units.continuous_val.matrix_elem i j
  change Continuous (fun x : (M E n)ˣ =>
    MvPolynomial.eval₂Hom (Int.castRingHom E) (ICv.coord x) p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval₂Hom_X']
    exact hp.mul (co i)

lemma closed_local (S : Set (MvPolynomial (Bi n) ℤ)) {L : Set (M E n)} (hl : IsClosed L)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ L) : IsClosed (H : Set (M E n)ˣ) := by
  have he : (H : Set (M E n)ˣ) =
      (⋂ p : S, {x : (M E n)ˣ | ICv.ev x p.val = 0}) ∩ (Units.val ⁻¹' L) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_preimage]
    exact (hH x).trans (and_congr_left' ⟨fun h p => h p.val p.property,fun h p hp => h ⟨p,hp⟩⟩)
  rw [he]
  exact (isClosed_iInter (fun p : S => isClosed_eq (continuous_eqn p.val) continuous_const)).inter
    (hl.preimage Units.continuous_val)

lemma compact_of_entries (hH : IsClosed (H : Set (M E n)ˣ))
    {O : Subring E} (hK : IsCompactGroup K O)
    {T : Set E} (ht : IsCompact T) (ho : T ⊆ O)
    (hc : ∀ x ∈ K, ∀ i j, x.val.val i j ∈ T) : IsCompact (K : Set H) := by
  let U := (T.matrix : Set (M E n))
  have hu : IsCompact U := ht.matrix
  have hp : IsCompact (U ×ˢ (unop ⁻¹' U)) :=
    hu.prod (opHomeomorph.symm.isCompact_preimage.mpr hu)
  have he : (K : Set H) = (Subtype.val : H → (M E n)ˣ) ⁻¹'
      (Units.embedProduct (M E n) ⁻¹' (U ×ˢ (unop ⁻¹' U))) := by
    ext x
    constructor
    · intro hx
      exact ⟨hc x hx,hc x⁻¹ (K.inv_mem hx)⟩
    · intro hx
      change (∀ i j, x.val.val i j ∈ T) ∧ (∀ i j, x.val.inv i j ∈ T) at hx
      exact (hK x).mpr fun i j => ⟨ho (hx.1 i j),ho (hx.2 i j)⟩
  rw [he]
  exact hH.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage hp)

lemma open_of_entries {O : Subring E} (ho : IsOpen (O : Set E))
    (hK : IsCompactGroup K O) : IsOpen (K : Set H) := by
  have he : (K : Set H) =
      ⋂ i, ⋂ j, {x : H | x.val.val i j ∈ O ∧ x.val.inv i j ∈ O} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact hK x
  rw [he]
  have hv : Continuous (fun x : H => x.val.val) := Units.continuous_val.comp continuous_subtype_val
  have hi : Continuous (fun x : H => x.val.inv) := Units.continuous_coe_inv.comp continuous_subtype_val
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (ho.preimage (hv.matrix_elem i j)).inter (ho.preimage (hi.matrix_elem i j))

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open Filter Topology LiuWeyl.WY

variable {E B : Type} [Field E] [Field B] {n : ℕ} {q : ℕ}

lemma periodic_entries (a : Equiv.Perm (Fin n)) (f : B →+* B) (hf : ∀ c, f c = c ^ q)
    (g : E →+* E) (W : PowerSeries B →+* E)
    (hg : ∀ z, g (W z) = W (PowerSeries.map f z)) (hi : Function.Injective W)
    {x : (M E n)ˣ} (hx : twistMap a g x = x)
    (hr : ∀ i j, x.val i j ∈ W.range) :
    ∀ i j, x.val i j ∈ finite_series W {c | c ^ (q ^ orderOf a) = c} := by
  have ex (i j) : ∃ z, W z = x.val i j := hr i j
  choose u hu using ex
  have step (i j) : u (a i) (a j) = PowerSeries.map f (u i j) := by
    apply hi
    rw [hu,←hg,hu]
    have eq := congrArg (fun y : (M E n)ˣ => y.val (a i) (a j)) hx
    change (twistMap a g x).val (a i) (a j) = x.val (a i) (a j) at eq
    rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at eq
    exact eq.symm
  intro i j
  refine ⟨u i j,hu i j,?_⟩
  intro k
  have iter (s : ℕ) : PowerSeries.coeff k (u ((a ^ s) i) ((a ^ s) j)) =
      PowerSeries.coeff k (u i j) ^ (q ^ s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ' a,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,step,
        PowerSeries.coeff_map,hf,ih,pow_succ q,pow_mul]
  have e := iter (orderOf a)
  rw [pow_orderOf_eq_one] at e
  exact e.symm

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued E Γ] [T2Space E]
    {H : Subgroup (M E n)ˣ} {K : Subgroup H}

theorem compact_periodic (a : Equiv.Perm (Fin n)) (f : B →+* B) (hq : 1 < q)
    (hf : ∀ c, f c = c ^ q) (g : E →+* E) (W : PowerSeries B →+* E)
    (hg : ∀ z, g (W z) = W (PowerSeries.map f z)) (hi : Function.Injective W)
    (ho : (Subfield.closure (Set.range W)).toSubring ⊓
      (Valued.v (R:=E)).valuationSubring.toSubring = W.range)
    (ht : Tendsto (fun j : ℕ => W PowerSeries.X ^ j) atTop (𝓝 0))
    {S : Set (MvPolynomial (Bi n) ℤ)} (hl : LocalCriterion S H a g W)
    (hH : IsClosed (H : Set (M E n)ˣ))
    (hK : IsCompactGroup K (Valued.v (R:=E)).valuationSubring.toSubring) :
    IsCompact (K : Set H) ∧ IsOpen (K : Set H) := by
  let O := (Valued.v (R:=E)).valuationSubring
  let T := {c : B | c ^ (q ^ orderOf a) = c}
  have hw (z) : W z ∈ O := by
    have he : W z ∈ (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring := by
      rw [show (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range from ho]
      exact ⟨z,rfl⟩
    exact he.2
  have hc : IsCompact (finite_series W T) :=
    compact_series W hw ht (finite_coefficients B (one_lt_pow₀ hq (orderOf_pos a).ne'))
  refine ⟨compact_of_entries hH hK hc ?_ ?_,open_of_entries (Valued.isOpen_valuationSubring E) hK⟩
  · rintro _ ⟨z,rfl,_⟩
    exact hw z
  · intro x hx
    obtain ⟨_,ha,he⟩ := (hl x.val).mp x.property
    apply periodic_entries a f hf g W hg hi he
    intro i j
    rw [←ho]
    exact ⟨ha i j,((hK x).mp hx i j).1⟩

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open Filter Topology

variable {E B : Type} [Field E] [Field B] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

/-- An integral power series map sends X to a topologically nilpotent
element as soon as its image contains some nonzero such element. -/
lemma tendsto_series_parameter (W : PowerSeries B →+* E)
    (hw : ∀ z, W z ∈ (Valued.v (R:=E)).valuationSubring)
    {x : E} (hx : x ∈ W.range) (hne : x ≠ 0)
    (ht : Tendsto (fun j : ℕ => x ^ j) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => W PowerSeries.X ^ j) atTop (𝓝 0) := by
  obtain ⟨z,rfl⟩ := hx
  have hn : z ≠ 0 := fun h => hne (by rw [h,map_zero])
  let d := z.order.toNat
  have hd : ∃ u : E, W PowerSeries.X ^ d = W z * u ∧ Valued.v u ≤ 1 := by
    obtain ⟨a,ha⟩ := PowerSeries.isUnit_divided_by_X_pow_order hn
    refine ⟨W a.inv,?_,hw a.inv⟩
    have he : (PowerSeries.X : PowerSeries B) ^ d * a.val = z := by
      rw [ha]
      exact PowerSeries.X_pow_order_mul_divXPowOrder
    rw [←map_pow,←map_mul,←he,mul_assoc,a.val_inv,mul_one]
  obtain ⟨u,hu,hvu⟩ := hd
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at ht ⊢
  intro γ _
  obtain ⟨k,hk⟩ := (ht γ trivial).exists
  change Valued.v.restrict (W z ^ k) < γ.val at hk
  filter_upwards [eventually_ge_atTop (d*k)] with j hj
  change Valued.v.restrict (W PowerSeries.X ^ j) < γ.val
  apply lt_of_le_of_lt _ hk
  rw [Valuation.restrict_le_iff,map_pow]
  refine (pow_le_pow_of_le_one zero_le (show Valued.v (W PowerSeries.X) ≤ 1 from hw _) hj).trans ?_
  rw [←map_pow,pow_mul,hu,mul_pow,map_mul,map_pow _ u]
  exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hvu)

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open Filter Topology IsLocalRing

variable {F : Type} [Field F] {n : ℕ}

theorem compact_inputs (p : ℕ) [Fact p.Prime] [CharP F p]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] (V : ValuationSubring (AC F))
    {S : Set (MvPolynomial (Bi n) ℤ)} {H : Subgroup (Mat n (Space V))ˣ} {K : Subgroup H}
    {a : Equiv.Perm (Fin n)} {σ : AutF F →* Equiv.Perm (Fin n)}
    (hv : V.comap (algebraMap F (AC F)) = v) (hin : Inputs p v V S H a)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ locus V σ)
    (hK : IsCompactGroup K (integers V).toSubring)
    (hp : ∀ t : v, Irreducible t → Tendsto (fun j : ℕ => embed V t.val ^ j) atTop (𝓝 0)) :
    IsCompact (K : Set H) ∧ IsOpen (K : Set H) := by
  obtain ⟨m,α,W,g,_,hq,_,hg,hi,hbase,ho,hl⟩ := hin
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v
  have hzero : embed V t.val ≠ 0 :=
    (map_ne_zero (embed V)).mpr (fun e => ht.ne_zero (Subtype.ext e))
  have hb : embed V t.val ∈ fieldBase V := by
    change embed V t.val ∈ closure (Set.range (embed V))
    exact subset_closure (Set.mem_range_self _)
  have hr : embed V t.val ∈ W.range := by
    rw [←ho]
    exact ⟨((hbase _).mp hb).1,(embed_mem v V hv _).mpr t.property⟩
  have hw (z) : W z ∈ integers V := by
    have hz : W z ∈ (Subfield.closure (Set.range W)).toSubring ⊓ (integers V).toSubring := by
      rw [ho]
      exact ⟨z,rfl⟩
    exact hz.2
  have hs := tendsto_series_parameter W hw hr hzero (hp _ ht)
  have hc : IsClosed (H : Set (Mat n (Space V))ˣ) :=
    closed_local S (show IsClosed (locus V σ) from isClosed_closure) hH
  exact compact_periodic a (iterateFrobenius (AC (ZMod p)) p m) hq (fun _ => rfl)
    g W hg hi ho hs hl hc hK

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open Filter Topology UniformSpace

variable {F : Type} [Field F] (v : ValuationSubring F) (V : ValuationSubring (AC F))
    (hv : V.comap (algebraMap F (AC F)) = v)

include hv

/-- Clear an algebraic denominator before passing to the completion.
This uses the integral-multiple argument of V4TwistedMatrixAdelicDiscreteness. -/
lemma clear_algebraic (x : AC F) :
    ∃ d : v, d ≠ 0 ∧ algebraMap F (AC F) d.val * x ∈ V := by
  letI : Algebra v (AC F) := Algebra.compHom (AC F) (algebraMap v F)
  letI hlin : IsScalarTower v F (AC F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsAlgebraic v x :=
    (@IsFractionRing.isAlgebraic_iff v F (AC F) _ _ _ _ _ _ _ _ hlin x).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨d,hd,hi⟩ := hx.exists_integral_multiple
  let i : v →+* V := (algebraMap v (AC F)).codRestrict V (by
    intro a
    change algebraMap F (AC F) a.val ∈ V
    rw [←ValuationSubring.mem_comap,hv]
    exact a.property)
  letI := i.toAlgebra
  letI ht : IsScalarTower v V (AC F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [Algebra.smul_def] at hi
  have hu : IsIntegral V (algebraMap v (AC F) d * x) :=
    @IsIntegral.tower_top v V (AC F) _ _ _ _ _ _ ht _ hi
  exact ⟨d,hd,V.mem_of_valuation_le_one _ ((ValuationRing.integers V (AC F)).isIntegral_iff_v_le_one.mp hu)⟩

lemma clear_complete (x : Space V) : ∃ d : v, d ≠ 0 ∧ embed V d.val * x ∈ integers V := by
  have ho : IsOpen {y : Space V | x-y ∈ integers V} :=
    (Valued.isOpen_valuationSubring (Space V)).preimage
      (f:=fun y : Space V => x-y) (continuous_const.sub continuous_id)
  obtain ⟨y,hy⟩ := Completion.denseRange_coe.exists_mem_open ho
    ⟨x,by change x-x ∈ integers V; rw [sub_self]; exact zero_mem _⟩
  obtain ⟨d,hd,he⟩ := clear_algebraic v V hv (WithVal.ofVal y)
  have hm : embed V d.val * (y : Space V) ∈ integers V := by
    have ht : incl V (algebraMap F (AC F) d.val * WithVal.ofVal y) ∈ integers V := by
      change Valued.v (↑(WithVal.toVal V.valuation (algebraMap F (AC F) d.val * WithVal.ofVal y)) : Space V) ≤ 1
      rw [Valued.valuedCompletion_apply,WithVal.valued_toVal,V.valuation_le_one_iff]
      exact he
    rw [map_mul] at ht
    exact ht
  have hh : x - (y : Space V) ∈ integers V := hy
  have hg := add_mem (mul_mem ((embed_mem v V hv _).mpr d.property) hh) hm
  rw [mul_sub,sub_add_cancel] at hg
  exact ⟨d,hd,hg⟩

lemma embed_lt (x y : F) : Valued.v (embed V x) < Valued.v (embed V y) ↔
    v.valuation x < v.valuation y := by
  by_cases hx : x = 0
  · subst x
    simp [pos_iff_ne_zero]
  have hp : 0 < Valued.v (embed V x) := by simp [pos_iff_ne_zero,hx]
  have hp' : 0 < v.valuation x := by simp [pos_iff_ne_zero,hx]
  have hm : Valued.v (embed V (y/x)) ≤ 1 ↔ v.valuation (y/x) ≤ 1 :=
    (embed_mem v V hv _).trans (v.valuation_le_one_iff _).symm
  rw [map_div₀,map_div₀,map_div₀,div_le_one₀ hp,div_le_one₀ hp'] at hm
  exact lt_iff_not_ge.trans ((not_congr hm).trans lt_iff_not_ge.symm)

/-- Powers of a uniformizer are cofinal in the neighbourhoods of zero.
The value group of the ambient completed algebraic closure need not be discrete. -/
theorem prime_tendsto [IsDiscreteValuationRing v] (t : v) (ht : Irreducible t) :
    Tendsto (fun j : ℕ => embed V t.val ^ j) atTop (𝓝 0) := by
  have hlt : v.valuation t.val < 1 := (v.valuation_lt_one_iff t).mp ht.not_isUnit
  have hn : t.val ≠ 0 := fun h => ht.ne_zero (Subtype.ext h)
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff]
  intro γ _
  obtain ⟨a,b,ha,hb,he⟩ := Valuation.restrict_exists_div_eq (Valued.v (R:=Space V)) γ
  let z := a/b
  have hp : 0 < Valued.v z := by unfold z; rw [map_div₀]; exact div_pos ha hb
  have ez : Valued.v.restrict z = γ.val := (map_div₀ _ a b).trans he
  obtain ⟨d,hd,hm⟩ := clear_complete v V hv z⁻¹
  have hle : Valued.v (embed V d.val) ≤ Valued.v z := by
    change Valued.v (embed V d.val * z⁻¹) ≤ 1 at hm
    rwa [map_mul,map_inv₀,←div_eq_mul_inv,div_le_one₀ hp] at hm
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd ht
  filter_upwards [eventually_ge_atTop (m+1)] with j hj
  change Valued.v.restrict (embed V t.val ^ j) < γ.val
  rw [←ez,Valuation.restrict_lt_iff,←map_pow]
  apply lt_of_lt_of_le _ hle
  rw [embed_lt v V hv,hu]
  change _ < v.valuation (u.val.val * t.val ^ m)
  rw [map_mul,map_pow,map_pow,(v.valuation_eq_one_iff _).mp u.isUnit,one_mul]
  refine lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hlt.le hj) ?_
  rw [pow_succ]
  exact (mul_lt_mul_of_pos_left hlt (by simp [pos_iff_ne_zero,hn])).trans_eq (mul_one _)

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen

theorem finite_reps {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {K : Subgroup H} (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) (b : H) :
    ∃ R : Finset H, (∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b K K) ∧
      ∀ a : H, a ∈ DoubleCoset.doubleCoset b K K → ∃! y : ↥R, y.val⁻¹ * a ∈ K := by
  classical
  let T := DoubleCoset.doubleCoset b K K
  have ht : IsCompact T := by
    let f := fun x : H × H => x.1*b*x.2
    have eq : T = f '' ((K : Set H) ×ˢ (K : Set H)) := by
      ext x
      unfold T
      rw [DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨y,hy,z,hz,rfl⟩
        exact ⟨(y,z),⟨hy,hz⟩,rfl⟩
      · rintro ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
        exact ⟨y,hy,z,hz,rfl⟩
    rw [eq]
    exact (hc.prod hc).image ((continuous_fst.mul continuous_const).mul continuous_snd)
  let q : H → H ⧸ K := QuotientGroup.mk
  letI : DiscreteTopology (H ⧸ K) := QuotientGroup.discreteTopology ho
  have ht' : (q '' T).Finite := (ht.image QuotientGroup.continuous_mk).finite_of_discrete
  letI : Fintype (q '' T) := ht'.fintype
  have pick (i : q '' T) : ∃ x ∈ T, q x = i.val := i.property
  choose r hr he using pick
  let R := Finset.univ.image r
  refine ⟨R,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hr i
  · intro a ha
    let i : q '' T := ⟨q a,a,ha,rfl⟩
    have hi : r i ∈ R := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    refine ⟨⟨r i,hi⟩,QuotientGroup.eq.mp (he i),?_⟩
    intro y hy
    apply Subtype.ext
    obtain ⟨j,_,ej⟩ := Finset.mem_image.mp y.property
    have eq : j = i := by
      apply Subtype.ext
      rw [←he j,ej]
      exact QuotientGroup.eq.mpr hy
    exact ej.symm.trans (congrArg r eq)

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen

theorem compact_K {F : Type} [Field F] {n : ℕ} (p : ℕ) [Fact p.Prime] [CharP F p]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] (V : ValuationSubring (AC F))
    {S : Set (MvPolynomial (Bi n) ℤ)} {H : Subgroup (Mat n (Space V))ˣ} {K : Subgroup H}
    {a : Equiv.Perm (Fin n)} {σ : AutF F →* Equiv.Perm (Fin n)}
    (hv : V.comap (algebraMap F (AC F)) = v) (hin : Inputs p v V S H a)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ locus V σ)
    (hK : IsCompactGroup K (integers V).toSubring) :
    IsCompact (K : Set H) ∧ IsOpen (K : Set H) :=
  compact_inputs p v V hv hin hH hK (prime_tendsto v V hv)

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open scoped Pointwise

variable {F : Type} [Field F]

/-- On each finite algebraic orbit a forward-stable subset is invariant. -/
lemma decomp_stable (V : ValuationSubring (AC F)) (γ : AutF F)
    (hg : ∀ z ∈ V, γ z ∈ V) : γ ∈ V.decompositionSubgroup F := by
  classical
  have back (z : AC F) (hz : γ z ∈ V) : z ∈ V := by
    let R := Set.range (fun g : AutF F => g z) ∩ (V : Set (AC F))
    have hR : R.Finite := by
      apply (((minpoly F z).aroots (AC F)).toFinset.finite_toSet).subset
      rintro _ ⟨⟨g,rfl⟩,_⟩
      rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_⟩
      change Polynomial.aeval (g.toAlgHom z) (minpoly F z) = 0
      rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
    letI : Finite R := hR
    let f : R → R := fun x => ⟨γ x.val,by
      obtain ⟨g,he⟩ := x.property.1
      exact ⟨⟨γ*g,congrArg γ he⟩,hg _ x.property.2⟩⟩
    have hi : Function.Injective f :=
      fun _ _ he => Subtype.ext (γ.injective (congrArg Subtype.val he))
    obtain ⟨x,he⟩ := Finite.surjective_of_injective hi (⟨γ z,⟨γ,rfl⟩,hz⟩ : R)
    have hx : x.val = z := γ.injective (congrArg Subtype.val he)
    exact hx ▸ x.property.2
  apply MulAction.mem_stabilizer_iff.mpr
  ext z
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change γ⁻¹ z ∈ V ↔ z ∈ V
  have eq : γ (γ⁻¹ z) = z := γ.apply_symm_apply z
  constructor
  · intro hz
    simpa only [eq] using hg _ hz
  · intro hz
    apply back
    rwa [eq]

end SatakeData.Frozen
end

noncomputable section
namespace SatakeData.Frozen
open IsLocalRing ResearchSupport.Defs.Ramanujan.C3.FrobWork

/-- Lift the arithmetic Frobenius for the specified extension of the place. -/
theorem frobenius_lift {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] [Finite (ResidueField v)]
    (V : ValuationSubring (AC F)) (hv : V.comap (algebraMap F (AC F)) = v) :
    ∃ δ : V.decompositionSubgroup F, ∀ x : V,
      V.valuation (δ.val x.val - x.val ^ Nat.card (ResidueField v)) < 1 := by
  have hp : (ringChar F).Prime := by rw [ringChar.eq F p]; exact Fact.out
  let v' : ResearchSupport.Defs.Ramanujan.C3.Place F := ⟨v,inferInstance⟩
  obtain ⟨φ,hφ,fix⟩ := make_phi (v:=v') (A:=V) hv hp
  obtain ⟨γ,hγ⟩ := by_compact V φ
    (simultaneous_all V φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all V))
  have hg : γ ∈ V.decompositionSubgroup F := by
    apply decomp_stable
    intro z hz
    obtain ⟨y,hy,_⟩ := hγ ⟨z,hz⟩
    exact (show y.val = γ z from hy) ▸ y.property
  refine ⟨⟨γ,hg⟩,?_⟩
  intro x
  obtain ⟨y,hy,hr⟩ := hγ x
  let q := Nat.card (ResidueField v)
  have hz : residue V (y - x^q) = 0 := by
    rw [map_sub,map_pow,hr,hφ]
    exact sub_self _
  have hl := (V.valuation_lt_one_iff (y - x^q)).mp ((residue_eq_zero_iff _).mp hz)
  change V.valuation (γ x.val - x.val ^ q) < 1
  rw [←hy]
  exact hl

end SatakeData.Frozen
end

namespace SatakeDiagonal
section Descent

variable {F : Type} [Field F]
variable {V : ValuationSubring (AlgebraicClosure F)}

lemma conjugate_value (g : V.decompositionSubgroup F) (x : (AlgebraicClosure F)) :
    V.valuation (g.val x) = V.valuation x := by
  have stable : V.valuation.IsEquiv (V.valuation.comap g.val.toRingHom) := by
    apply Valuation.isEquiv_of_val_le_one
    intro z
    change V.valuation z ≤ 1 ↔ V.valuation (g.val z) ≤ 1
    rw [V.valuation_le_one_iff, V.valuation_le_one_iff]
    refine ⟨fun hz => (g • (⟨z,hz⟩ : V)).property, ?_⟩
    intro h
    have back : g.val.symm (g.val z) ∈ V := (g⁻¹ • (⟨g.val z,h⟩ : V)).property
    simpa only [AlgEquiv.symm_apply_apply] using back
  obtain ⟨d,a,hd,_,hpow⟩ := V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  rw [← map_pow] at hpow
  have step : V.valuation (g.val (x^d)) = V.valuation (g.val (algebraMap F (AlgebraicClosure F) a)) :=
    stable.eq_iff.mp hpow
  apply (pow_left_inj₀ zero_le zero_le hd.ne').mp
  simpa only [map_pow] using (step.trans
    ((congrArg V.valuation (g.val.commutes a)).trans hpow.symm))

variable {n : ℕ}

lemma fixed_degree
    (σ : ((AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F)) →* Equiv.Perm (Fin n))
    (g : V.decompositionSubgroup F) (t : V.valuation.Completion)
    (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) V.valuation.Completion)
    (ht : t ≠ 0) (ht' : Valued.v t < 1)
    (diag : ∀ i, A i i = t ^ d i)
    (loc : A ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion |
      ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        ((∀ i j, IsSeparable F (b i j)) ∧
          ∀ γ : (AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F), ∀ i j, b (σ γ i) (σ γ j) = γ (b i j)) ∧
        ∀ i j, a i j = (↑(WithVal.toVal V.valuation (b i j)) : V.valuation.Completion)}) :
    ∀ i, d (σ g.val i) = d i := by
  let E := V.valuation.Completion
  let M := Matrix (Fin n) (Fin n) E
  let U := fun i : Fin n => {X : M | Valued.v.restrict (X i i) = Valued.v.restrict (A i i)}
  have op (i : Fin n) : IsOpen (U i) := by
    have hn : Valued.v.restrict (A i i) ≠ 0 := (map_ne_zero _).mpr
      (by rw [diag]; exact zpow_ne_zero _ ht)
    exact (Valued.isOpen_sphere E hn).preimage
      (show Continuous (fun X : M => X i i) from continuous_apply_apply i i)
  intro i
  let j := σ g.val i
  obtain ⟨Y, ⟨hi,hj⟩, b, hb, hy⟩ := mem_closure_iff.mp loc
    (U i ∩ U j) ((op i).inter (op j)) ⟨rfl,rfl⟩
  have val (l : Fin n) (hl : Y ∈ U l) : V.valuation (b l l) = Valued.v (A l l) := by
    have h : Valued.v (Y l l) = Valued.v (A l l) := Valued.v.restrict_inj.mp hl
    rw [hy] at h
    exact (Valued.valuedCompletion_apply (WithVal.toVal V.valuation (b l l))).symm.trans h
  have he : Valued.v (A j j) = Valued.v (A i i) := by
    rw [← val j hj, ← val i hi, show b j j = g.val (b i i) from hb.2 g.val i i]
    exact conjugate_value g _
  rw [diag, diag, map_zpow₀, map_zpow₀] at he
  exact (zpow_right_strictAnti₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ht)) ht').injective he

end Descent
end SatakeDiagonal

open SatakeData SatakeData.Frozen SatakeData.Cartan LiuWeyl
set_option maxHeartbeats 3600000 in
theorem Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (H: Subgroup (M E)ˣ) (K: Subgroup H) (t: E),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let upper := fun (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    t∈base → ∀ ht : t ≠ 0, (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) →
    let invariant := fun e : X => ∀ g : V.decompositionSubgroup F,
      ∀ i, deg e (σ g.val i) = deg e i
    let dominant := fun e : X => invariant e ∧ ∀ d ∈ pos, 0 ≤ pair d.1 e
    IsCompact (K : Set H) ∧ IsOpen (K : Set H) ∧
    (∀ b : H, ∃ R, reps b R) ∧
    (∀ e : X, invariant e → ∃ a : H, a.val.val = T w (fun i => (Units.mk0 t ht) ^ e i)) ∧
    (∀ x : H, ∃! e : X, dominant e ∧ ∃ a : H,
      a.val.val = T w (fun i => (Units.mk0 t ht) ^ e i) ∧
      x ∈ DoubleCoset.doubleCoset a K K) ∧
    (∀ x : H, ∃! e : X, ∃ b : H, upper b e ∧ ∃ a∈K, x=b*a) ∧
    (∀ b e, upper b e → invariant e) ∧
    ∀ z : J → kˣ, ∃! φ : H → ℂ, norm z φ) := by
  classical
  intro p n r hp F k iF hc ik hak ι v hv hvf
    I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv hi
    H K t base upper norm reps hH hK hbase ht hpi invariant dominant
  obtain ⟨δ,hδ⟩ := frobenius_lift p v V hvv
  have hs (γ : Γ) := (hdual γ).2.1
  have hi' : Inputs p v V S H (σ δ.val) :=
    descentProof p F v V n S G σ δ H hvv hopen hG hs hi hδ hH
  have hcpt := compact_K p v V (K:=K) (σ:=σ) hvv hi' hH hK
  refine ⟨hcpt.1,hcpt.2,finite_reps hcpt.1 hcpt.2,?_⟩
  have h1 : (1 : E) ∈ base := by
    apply subset_closure
    refine ⟨(1 : F), ?_⟩
    simp only [inc, map_one, WithVal.toVal_one, UniformSpace.Completion.coe_one]
  have hlt : Valued.v t < 1 := by
    have ha := (hpi t hbase).mpr ⟨1,h1,O.one_mem,(mul_one t).symm⟩
    change Valued.v t ≤ 1 ∧ (t = 0 ∨ ¬ Valued.v t⁻¹ ≤ 1) at ha
    have hx := ha.2.resolve_left ht
    rw [map_inv₀,not_le,one_lt_inv₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ht))] at hx
    exact hx
  have fixed (b : H) (e : X) (he : upper b e) : invariant e :=
    fun g i => SatakeDiagonal.fixed_degree σ g t (deg e) b.val.val ht hlt
      (fun j => (he j j le_rfl).trans (ite_eq_left rfl)) ((hH _).mp b.property).2 i
  obtain ⟨m,α,W,θ,card,hcard,hcst,hact,hinj,hfld,hint,hlocal⟩ := hi'
  have hcbase : (fieldBase V : Set E) = closure (Set.range (embed V)) := rfl
  have hm : t ∈ fieldBase V := hbase
  obtain ⟨htd,hpu,_⟩ := ground_facts v (embed V) (embed_mem v V hvv)
    (fieldBase V) hcbase t hm ht hpi
  have ha := supplied_covers (w:=w) (D:=D) (h:=h) (G:=G) (S:=S) (q:=q)
    α (incl V) hG hMG hreg (σ δ.val) θ (hs _) (hfix _) p m card hcard
    W hact hinj (fieldBase V) (integers V) hfld hint H K hlocal hK (asUnit _ hm ht) htd hpu
  have res := finish_local ha invariant (fun e he => he δ) fixed
  refine ⟨res.1,res.2.1,res.2.2.1,fixed,?_⟩
  intro z
  exact res.2.2.2 (fun e => (∏ i, ι (z i).val ^ e i) *
    (Real.sqrt (q : ℝ) : ℂ) ^ (-(∑ d ∈ pos, pair d.1 e)))
