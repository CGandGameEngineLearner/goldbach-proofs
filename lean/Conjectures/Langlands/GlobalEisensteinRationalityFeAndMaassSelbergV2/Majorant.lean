import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Radicals
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Series

namespace GlobalSeries
open AdelicHN Matrix IsDedekindDomain
open scoped Matrix WithZero
noncomputable section

variable {A F : Type} [CommRing A] [Field F] {m : ℕ}

def central (m : ℕ) (z : Aˣ) : H m A := torus (fun _ => z)

def cuspidal (Γ K N : Subgroup (Big m A)) (f : Big m A → ℂ) : Prop :=
  ∀ g : Big m A,
    let H₀ := Γ.comap N.subtype ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype)
    ∀ S : Finset (N ⧸ H₀), (∀ x : N ⧸ H₀, x ∈ S) → ∑ x ∈ S, f (x.out.val * g) = 0

structure SectionData (φ : F →+* A) (K : Subgroup (Big m A)) (f : Big m A → ℂ) : Prop where
  left : ∀ a ∈ Levi m A ⊓ rationals φ (m+m), ∀ x, f (a*x) = f x
  invN : ∀ u ∈ radical A (m+m) m, ∀ x, f (u*x) = f x
  right : ∀ k ∈ K, ∀ x, f (x*k) = f x
  center : ∀ a b : Aˣ, ∀ x, ‖f (pair (central m a) (central m b) * x)‖ = ‖f x‖
  cusp : ∀ (r : ℕ) (s : Bool), 1 ≤ r → r < m →
    cuspidal (rationals φ (m+m)) K (smallRad A m r s) f

lemma block_cusp {φ : F →+* A} {K : Subgroup (Big m A)} {f : Big m A → ℂ}
    (hf : SectionData φ K f) {s : Bool} {r : ℕ} (hr : 1 ≤ r) (hm : r < m) :
    cuspidal (Levi m A ⊓ rationals φ (m+m)) K (smallRad A m r s) f := by
  have h : (Levi m A ⊓ rationals φ (m+m)).comap (smallRad A m r s).subtype =
      (rationals φ (m+m)).comap (smallRad A m r s).subtype := by
    ext u
    exact ⟨fun e => e.2,fun e => ⟨small_le _ _ hm u.property,e⟩⟩
  unfold cuspidal
  rw [h]
  exact hf.cusp r s hr hm

lemma remove_radical {φ : F →+* A} {K : Subgroup (Big m A)} {f : Big m A → ℂ}
    (hf : SectionData φ K f) (a b : H m A) {u : Big m A} (hu : u ∈ radical A (m+m) m)
    (k : Big m A) : f (pair a b * u * k) = f (pair a b * k) := by
  have h := hf.invN _ (pair_conj a b hu) (pair a b * k)
  rwa [mul_assoc (pair a b * u),inv_mul_cancel_left] at h

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def Shape (φ : F →+* A) (O : Subring A) (u : Aˣ) (T : Finset (H m A)) (x : H m A) :=
  ∃ γ ∈ rationals φ m, ∃ l : ℤ, ∃ b ∈ T, ∃ h ∈ compactGroup O m,
    x = γ * central m (u^l) * b * h

set_option maxHeartbeats 600000 in
theorem shapes [NeZero m] [Infinite F] [Finite (HeightOneSpectrum S)]
    (hpart : partProperty R S F) {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {D : H m (Adele R S F) → Space F m → ℤ} (hf : frameProperty m u D)
    {K : Subgroup (Big m (Adele R S F))}
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex) (s : Bool) :
    ∃ T : Finset (H m (Adele R S F)), ∀ f, SectionData (AdelicHN.diag R S) K f →
      ∀ x y, ∀ k ∈ compactGroup (integers R S F) (m+m), f (side s x y * k) ≠ 0 →
        Shape (AdelicHN.diag R S) (integers R S F) u T x := by
  classical
  let O := integers R S F
  let φ : F →+* Adele R S F := AdelicHN.diag R S
  obtain ⟨L,hL,conj⟩ := level O K hK s
  obtain ⟨T,a,C,_,cov⟩ := hf
  obtain ⟨c,hc,kill⟩ := contract_finite O φ ad_denominators ad_units (scale_approx hpart hu) L hL T
  let W := (finite_window m 0 (m*c)).toFinset
  refine ⟨(W ×ˢ T).image (fun z => scaleDiag u z.1 * z.2),?_⟩
  intro f h x y k hk hn
  obtain ⟨l,hl,_,_,γ,hγ,b,hb,v,hv,rfl⟩ := cov x
  by_cases he : ∃ r, gapAt l r c
  · obtain ⟨r,hr⟩ := he
    have hcon := transfer (φ := φ) (K := K) (s := s) (k := k)
      (fun z hz => conj z hz k hk) hr.2.1 (kill l r hr b hb v hv) y
    have hz := cusp_zero _ _ _ hcon h.left h.right (block_cusp (s := s) h hr.1 hr.2.1 (side s (scaleDiag u l * b * v) y * k))
    exfalso
    apply hn
    rw [mul_assoc γ, mul_assoc γ, ← put_left, mul_assoc, h.left _ ⟨put_mem _ _,put_rat _ hγ⟩]
    exact hz
  · have hw : (fun i => l i - l 0) ∈ W := by
      simpa only [W,Set.Finite.mem_toFinset] using small_spread l hl hc he
    refine ⟨γ,hγ,l 0,_,Finset.mem_image.mpr ⟨(_,b),Finset.mem_product.mpr ⟨hw,hb⟩,rfl⟩,v,hv,?_⟩
    rw [scale_mod_center u l]
    simp only [central,mul_assoc]

lemma compact_pair (O : Subring A) {a b : H m A} (ha : a ∈ compactGroup O m)
    (hb : b ∈ compactGroup O m) : pair a b ∈ compactGroup O (m+m) :=
  pair_rat (φ := O.subtype) ha hb

set_option maxHeartbeats 850000 in
lemma bounded {φ : F →+* A} {O : Subring A} {u : Aˣ} {K : Subgroup (Big m A)}
    (hK : (K.subgroupOf (compactGroup O (m+m))).FiniteIndex)
    {f : Big m A → ℂ} (hf : SectionData φ K f) (U V : Finset (H m A)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ∀ k ∈ compactGroup O (m+m),
      Shape φ O u U x → Shape φ O u V y → ‖f (pair x y * k)‖ ≤ B := by
  classical
  obtain ⟨T,cover⟩ := finite_right_reps K _ hK
  let J := (↥U × ↥V) × ↥T
  let b : J → ℝ := fun z => ‖f (pair z.1.1.val z.1.2.val * z.2.val)‖
  refine ⟨∑ j, b j,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  rintro _ _ k hk ⟨α,hα,i,a,ha,v,hv,rfl⟩ ⟨β,hβ,j,d,hd,w,hw,rfl⟩
  obtain ⟨z,hz,t,ht,e⟩ := cover _ (Subgroup.mul_mem _ (compact_pair O hv hw) hk)
  rw [← pair_mul,← pair_mul,← pair_mul,mul_assoc _ (pair v w),e,
      ← mul_assoc, hf.right t ht, mul_assoc, mul_assoc,hf.left (pair α β) ⟨pair_mem α β,pair_rat hα hβ⟩,
      hf.center]
  let j₀ : J := ((⟨a,ha⟩,⟨d,hd⟩),⟨z,hz⟩)
  change b j₀ ≤ _
  exact Finset.single_le_sum (f := b) (fun _ _ => norm_nonneg _) (Finset.mem_univ j₀)

end
end GlobalSeries

namespace GlobalSeries
open Matrix AdelicHN IsDedekindDomain HeightOneSpectrum WithZero
open scoped Matrix WithZero
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {m : ℕ}

lemma clear_family [Finite (HeightOneSpectrum S)] {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {I : Type} [Fintype I] (x : I → Adele R S F) :
    ∃ (c : Fˣ) (B : ℤ), ∀ i, ((u^B).val * AdelicHN.diag R S c.val) * x i ∈ integers R S F := by
  classical
  obtain ⟨c,hc⟩ := many_poles (fun i => (x i).1)
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  let v := fun z : I × HeightOneSpectrum S =>
    (Valued.v (placeInf z.2 (x z.1 * AdelicHN.diag R S c.val))).log
  let s := insert (0 : ℤ) (Finset.univ.image v)
  let B := s.max' (Finset.insert_nonempty 0 _)
  have hb : 0 ≤ B := Finset.le_max' s 0 (Finset.mem_insert_self _ _)
  obtain ⟨hf,hi⟩ := hu.pow B hb
  refine ⟨c,B,fun i => ?_⟩
  rw [mul_assoc,mul_comm (AdelicHN.diag R S c.val),mem_integers]
  constructor
  · intro p
    rw [map_mul,hf,one_mul]
    exact hc i p
  · intro p
    have he : Valued.v (placeInf p (x i * AdelicHN.diag R S c.val)) ≤ exp B :=
      le_exp_of_log_le (Finset.le_max' s (v (i,p))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)))
    rw [map_mul,map_mul,hi]
    exact (mul_le_mul_of_nonneg_left he zero_le).trans (by rw [← exp_add,neg_add_cancel,exp_zero])

lemma box_of_clear {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {x : F} {n : ℤ} (h : (u^n).val * AdelicHN.diag R S x ∈ integers R S F) :
    Box R S n x := by
  rw [mem_integers] at h
  constructor
  · intro p
    have h' := h.1 p
    rw [map_mul,map_mul,val_zpow Valued.v (placeFin p) u 0 (by rw [hu.1,map_one,exp_zero]),
      mul_zero,exp_zero,one_mul] at h'
    exact (val_diag p x).symm.trans_le h'
  · intro p
    have h' := h.2 p
    rw [map_mul,map_mul,val_zpow Valued.v (placeInf p) u (-1) (hu.2 p),mul_neg_one,exp_neg] at h'
    rw [← val_diag p x]
    have hv := (inv_mul_le_iff₀ (show 0 < exp n from lt_of_le_of_ne zero_le exp_ne_zero.symm)).mp h'
    rwa [mul_one] at hv

variable {A : Type} [CommRing A]

lemma bottom_matrix {x g k : Big m A} {b : H m A} {z : Aˣ}
    (h : rows (x * g) = (central m z).val * b.val * rows k) (i : Fin m) (j : Fin (m+m)) :
    rows x i j = z.val * ((b.val * rows k) * g.inv) i j := by
  have h' : rows x = (central m z).val * ((b.val * rows k) * g.inv) := by
    rw [← mul_inv_cancel_right x g,rows_mul,h,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    rfl
  rw [h']
  change (diagonal (fun _ : Fin m => z.val) * ((b.val * rows k) * g.inv)) i j = _
  rw [Matrix.diagonal_mul]

lemma entries_integral (O : Subring A) (g : Big m A) (b : H m A) {d : A}
    (hd : ∀ i p j t, d * (b.val i p * g.inv t j) ∈ O)
    {k : Big m A} (hk : k ∈ compactGroup O (m+m)) (i : Fin m) (j : Fin (m+m)) :
    d * ((b.val * rows k) * g.inv) i j ∈ O := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply O.sum_mem
  intro t _
  rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply O.sum_mem
  intro p _
  rw [show d * (b.val i p * rows k p t * g.inv t j) =
      d * (b.val i p * g.inv t j) * rows k p t by ring]
  exact O.mul_mem (hd i p j t) (((mem_compact O k).mp hk).1 _ _)

lemma row_exists [NeZero m] (x : Big m F) :
    ∃ j : Fin (m+m), rows x 0 j ≠ 0 := by
  by_contra! hn
  have e := congrArg (fun B : Mat (m+m) F => B (hi (0 : Fin m)) (hi 0)) x.val_inv
  change (x.val * x.inv) (hi (0 : Fin m)) (hi 0) = (1 : Mat (m+m) F) (hi 0) (hi 0) at e
  rw [Matrix.mul_apply,one_apply_eq,Finset.sum_eq_zero (fun j _ => by
    change rows x 0 j * _ = _
    rw [hn j,zero_mul])] at e
  exact zero_ne_one e

def UniformBox (u : (Adele R S F)ˣ) (c : Fˣ) (B : ℤ)
    (T : Finset (H m (Adele R S F))) (g : Big m (Adele R S F)) :=
  ∀ b ∈ T, ∀ i p j t, ((u^B).val * AdelicHN.diag R S c.val) * (b.val i p * g.inv t j) ∈ integers R S F

theorem uniform_box [Finite (HeightOneSpectrum S)] {u : (Adele R S F)ˣ} (hu : uniformScale u)
    (T : Finset (H m (Adele R S F))) (g : Big m (Adele R S F)) :
    ∃ (c : Fˣ) (B : ℤ), UniformBox u c B T g := by
  obtain ⟨c,B,h⟩ := clear_family hu (fun z : ↥T × (Fin m × Fin m) × (Fin (m+m) × Fin (m+m)) =>
    z.1.val.val z.2.1.1 z.2.1.2 * g.inv z.2.2.2 z.2.2.1)
  exact ⟨c,B,fun b hb i p j t => h (⟨b,hb⟩,(i,p),j,t)⟩

set_option maxHeartbeats 500000 in
theorem row_boxes {u : (Adele R S F)ˣ} (hu : uniformScale u) {c : Fˣ} {B : ℤ}
    {T : Finset (H m (Adele R S F))} {g : Big m (Adele R S F)} (H₀ : UniformBox u c B T g)
    {b : H m (Adele R S F)} (hb : b ∈ T) {l : ℤ}
    {k : Big m (Adele R S F)} (hk : k ∈ compactGroup (integers R S F) (m+m))
    {X : Big m F}
    (hX : rows (GeneralLinearGroup.map (AdelicHN.diag R S) X * g) =
      (central m (u^l)).val * b.val * rows k) :
    ∀ i j, Box R S (B-l) (c.val * rows X i j) := by
  intro i j
  have he : AdelicHN.diag R S (rows X i j) = (u^l).val * ((b.val * rows k) * g.inv) i j :=
    bottom_matrix hX i j
  apply box_of_clear hu
  rw [map_mul,he,← mul_assoc (AdelicHN.diag R S c.val),← mul_assoc,← mul_assoc, mul_right_comm (u^(B-l)).val,← Units.val_mul,← zpow_add,
    sub_add_cancel]
  exact entries_integral _ g b (H₀ b hb) hk i j

end
end GlobalSeries

namespace GlobalSeries
open Matrix AdelicHN IsDedekindDomain HeightOneSpectrum
open scoped Matrix WithZero
noncomputable section

variable {R S F A : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [CommRing A] {m : ℕ}

abbrev Cosets (φ : F →+* A) (m : ℕ) :=
  (rationals φ (m+m)) ⧸ ((Para m A ⊓ rationals φ (m+m)).subgroupOf (rationals φ (m+m)))

def rep {φ : F →+* A} (i : Cosets φ m) : Big m A := i.out.val⁻¹

lemma rep_mem {φ : F →+* A} (i : Cosets φ m) : rep i ∈ rationals φ (m+m) :=
  (rationals φ (m+m)).inv_mem i.out.property

lemma rep_unique {φ : F →+* A} {i j : Cosets φ m}
    {a b : H m A} (e : rows (pair 1 a * rep i) = rows (pair 1 b * rep j)) : i = j := by
  have h := rows_eq e
  have h' := (Para m A).mul_mem ((Para m A).inv_mem (levi_le (pair_mem 1 a)))
    ((Para m A).mul_mem h (levi_le (pair_mem 1 b)))
  rw [show (pair 1 a)⁻¹ * (pair 1 a * rep i * (pair 1 b * rep j)⁻¹ * pair 1 b) =
      rep i * (rep j)⁻¹ by group] at h'
  have he : i.out⁻¹ * j.out ∈ (Para m A ⊓ rationals φ (m+m)).subgroupOf (rationals φ (m+m)) := by
    refine ⟨?_,(i.out⁻¹ * j.out).property⟩
    unfold rep at h'
    rw [inv_inv] at h'
    exact h'
  exact (QuotientGroup.out_eq' i).symm.trans
    ((QuotientGroup.eq.mpr he).trans (QuotientGroup.out_eq' j))

variable [Finite (HeightOneSpectrum S)] (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ)

lemma pair_degree (a b : H m (Adele R S F)) :
    volumeDeg v w (pair a b) = volumeDeg v w a + volumeDeg v w b := by
  have aux {L : Type} [Field L] (p : Adele R S F →+* L) (V : Valuation L ℤᵐ⁰) :
      logDet p V (pair a b) = logDet p V a + logDet p V b := by
    have h (x : H m (Adele R S F)) : V (p x.val.det) ≠ 0 :=
      V.ne_zero_iff.mpr ((GeneralLinearGroup.det x).isUnit.map p).ne_zero
    change (V (p (block a.val 0 0 b.val).det)).log = _
    rw [det_block,map_mul,map_mul,WithZero.log_mul (h a) (h b)]
    rfl
  unfold volumeDeg
  rw [changeSum v (ldFin a) (ldFin (pair a b)) (ldFin b) (ldFin_finite a) (ldFin_finite b)
    (fun _ => aux _ _),changeSum w (ldInf a) (ldInf (pair a b)) (ldInf b) (Set.toFinite _) (Set.toFinite _)
    (fun _ => aux _ _)]
  omega

omit [Finite (HeightOneSpectrum S)] in
lemma uni_degree {x : Big m (Adele R S F)} (hx : x ∈ radical (Adele R S F) (m+m) m) :
    volumeDeg v w x = 0 := by
  obtain ⟨Y,he⟩ := unipotent hx
  have h : x.val.det = 1 := by rw [he,det_block,det_one,one_mul]
  simp [volumeDeg,ldFin,ldInf,logDet,h]

lemma degree_at {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
    (hp : ProductFormula v w F)
    {g k x : Big m (Adele R S F)} {a b : H m (Adele R S F)}
    (hk : k ∈ compactGroup (integers R S F) (m+m)) (hx : x ∈ radical (Adele R S F) (m+m) m)
    {i : Cosets (AdelicHN.diag (F := F) R S) m} (e : rep i * g = pair a b * x * k) :
    volumeDeg v w a - volumeDeg v w b = volumeDeg v w g - 2 * volumeDeg v w b := by
  have h := congrArg (volumeDeg v w) e
  obtain ⟨γ,hγ⟩ := rep_mem i
  rw [← hγ,volume_mul,volume_rat _ _ hp,volume_mul,volume_unit _ _ hk,
    volume_mul,uni_degree _ _ hx,pair_degree] at h
  omega

lemma degree_shape {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
    (hp : ProductFormula v w F) {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {γ k b : H m (Adele R S F)} (hγ : γ ∈ rationals (AdelicHN.diag R S) m)
    (hk : k ∈ compactGroup (integers R S F) m) (l : ℤ) :
    volumeDeg v w (γ * torus (fun _ => u^l) * b * k) = volumeDeg v w b - delta w * m * l := by
  obtain ⟨c,rfl⟩ := hγ
  rw [volume_mul,volume_mul,volume_mul,volume_rat _ _ hp,volume_unit _ _ hk,
    show torus (fun _ : Fin m => u^l) = scaleDiag u (fun _ => l) from rfl,volume_scale _ _ hu]
  simp
  ring

end
end GlobalSeries

namespace GlobalSeries
open Matrix AdelicHN IsDedekindDomain
open scoped Matrix WithZero
noncomputable section
variable {R S F A : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [CommRing A] {m q : ℕ}

lemma corrected_rows {g k r : Big m A} {x y β b h : H m A} (z : Aˣ)
    {v : Big m A} (hv : v ∈ radical A (m+m) m)
    (e : r * g = pair x y * v * k) (ey : y = β * central m z * b * h) :
    rows (pair 1 β⁻¹ * r * g) = (central m z).val * b.val * rows (pair 1 h * k) := by
  rw [mul_assoc,e,rows_pair,mul_assoc,rows_pair,rows_radical hv,rows_pair,ey]
  rw [← Matrix.mul_assoc, ← Units.val_mul,mul_assoc β, mul_assoc β,inv_mul_cancel_left,
    Units.val_mul,Units.val_mul,Matrix.mul_assoc,Matrix.mul_assoc]

variable [Finite (HeightOneSpectrum S)] {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}

def TwistData (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ) (q : ℕ)
    (s : ℂ) (f t : Big m (Adele R S F) → ℂ) : Prop :=
  ∀ g, t g ≠ 0 → ∃ (x y : H m (Adele R S F)) (r k : Big m (Adele R S F)),
    r ∈ radical (Adele R S F) (m+m) m ∧ k ∈ compactGroup (integers R S F) (m+m) ∧
    g = pair x y * r * k ∧
    t g = (((q : ℝ) ^ (volumeDeg v w x - volumeDeg v w y) : ℝ) : ℂ) ^ (s + ((m : ℂ) / 2)) * f g

def Classified (u : (Adele R S F)ˣ) (U V : Finset (H m (Adele R S F)))
    (f : Big m (Adele R S F) → ℂ) : Prop :=
  ∀ x y, ∀ k ∈ compactGroup (integers R S F) (m+m), f (pair x y * k) ≠ 0 →
    Shape (AdelicHN.diag R S) (integers R S F) u U x ∧ Shape (AdelicHN.diag R S) (integers R S F) u V y

set_option maxHeartbeats 900000 in
theorem encode_term [NeZero m] (hp : ProductFormula v w F) (hd : 0 < delta w)
    {u : (Adele R S F)ˣ} (hu : uniformScale u)
    (hq : 1 < q) {s : ℂ} (hs : (m : ℝ) / 2 < s.re)
    {K : Subgroup (Big m (Adele R S F))} {f t : Big m (Adele R S F) → ℂ}
    (hf : SectionData (AdelicHN.diag R S) K f) (ht : TwistData v w q s f t)
    {U V : Finset (H m (Adele R S F))} (hshape : Classified u U V f)
    {C : ℝ} (hC : ∀ x y, ∀ k ∈ compactGroup (integers R S F) (m+m),
      Shape (AdelicHN.diag R S) (integers R S F) u U x → Shape (AdelicHN.diag R S) (integers R S F) u V y →
      ‖f (pair x y * k)‖ ≤ C)
    {g : Big m (Adele R S F)} {c : Fˣ} {B : ℤ} (hb : UniformBox u c B V g)
    {D : ℤ} (hD : ∀ b ∈ V, D ≤ volumeDeg v w b)
    (i : Cosets (AdelicHN.diag (F := F) R S) m) (hne : t (rep i * g) ≠ 0) :
    ∃ (n : ℕ) (X : Big m F) (a : H m (Adele R S F)),
      GeneralLinearGroup.map (AdelicHN.diag R S) X = pair 1 a * rep i ∧
      (∀ j l, Box R S n (c.val * rows X j l)) ∧
      ‖t (rep i * g)‖ ≤
        ((q : ℝ) ^ (((volumeDeg v w g + 2 * delta w * m * B - 2 * D : ℤ) : ℝ) *
          (s.re + (m : ℝ) / 2)) * C) *
        (q : ℝ) ^ (-(2 * ((delta w).toNat : ℝ) * m * (s.re + (m : ℝ) / 2)) * (n : ℝ)) := by
  obtain ⟨x,y,r,k,hr,hk,he,ht'⟩ := ht _ hne
  have hval : f (rep i * g) = f (pair x y * k) := by rw [he,remove_radical hf _ _ hr]
  rw [hval] at ht'
  have hn : f (pair x y * k) ≠ 0 := fun hh => hne (by rw [ht',hh,mul_zero])
  obtain ⟨hx,hy⟩ := hshape x y k hk hn
  have hnorm := hC x y k hk hx hy
  obtain ⟨β,hβ,l,b,hb',h,hh,ey⟩ := hy
  have hm : pair 1 β⁻¹ * rep i ∈ rationals (AdelicHN.diag R S) (m+m) :=
    Subgroup.mul_mem _ (pair_rat (Subgroup.one_mem _) (Subgroup.inv_mem _ hβ)) (rep_mem i)
  obtain ⟨X,hX⟩ := hm
  have hrows := corrected_rows (u^l) hr he ey
  rw [← hX] at hrows
  have hbox := row_boxes hu hb hb' (Subgroup.mul_mem _ (compact_pair _ (Subgroup.one_mem _) hh) hk) hrows
  obtain ⟨j,hj⟩ := row_exists X
  have hl := box_nonneg hp hd (mul_ne_zero c.ne_zero hj) (hbox _ _)
  refine ⟨(B-l).toNat,X,β⁻¹,hX,by rw [Int.toNat_of_nonneg hl]; exact hbox,?_⟩
  rw [ht']
  apply compare_term hq hs _ hnorm
  rw [Int.toNat_of_nonneg hd.le,Int.toNat_of_nonneg hl,degree_at hp hk hr he,ey,central,degree_shape hp hu hβ hh l]
  linarith [hD b hb']

set_option maxHeartbeats 1200000 in
theorem converges [Infinite F] (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (hq : 1 < q)
    (hr : finiteResidues R) (hsq : ∀ I : Ideal S, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = q ^ m)
    (ha : partProperty R S F) (hm : 0 < m)
    {K : Subgroup (Big m (Adele R S F))}
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex)
    {f t : Big m (Adele R S F) → ℂ} (hf : SectionData (AdelicHN.diag R S) K f)
    {s : ℂ} (hs : (m : ℝ) / 2 < s.re) (ht : TwistData v (weight (S := S) q) q s f t)
    (g : Big m (Adele R S F)) : Summable (fun i : Cosets (AdelicHN.diag (F := F) R S) m => t (rep i * g)) := by
  classical
  let w := weight (S := S) q
  let φ : F →+* Adele R S F := AdelicHN.diag R S
  have : NeZero m := ⟨hm.ne'⟩
  have := base_infinite S F
  obtain ⟨u,hu⟩ := uniformScale_exists (R := R) (S := S) (F := F)
  have hframe := lattice_reduction v w m hp hd hr (finite_of_powers hq hsq) ha hu
  obtain ⟨U,hU⟩ := shapes ha hu hframe hK false
  obtain ⟨V,hV⟩ := shapes ha hu hframe hK true
  have hclass : Classified u U V f := fun x y k hk hn =>
    ⟨hU f hf x y k hk hn,hV f hf y x k hk hn⟩
  obtain ⟨C,hC,hbound⟩ := bounded (u := u) hK hf U V
  obtain ⟨c,B,hB⟩ := uniform_box hu V g
  obtain ⟨D,hD⟩ := (V.finite_toSet.image (volumeDeg v w)).bddBelow
  have lower : ∀ b ∈ V, D ≤ volumeDeg v w b := fun b hb => hD ⟨b,hb,rfl⟩
  let a := fun i : Cosets φ m => t (rep i * g)
  choose n X y he hx hn using fun i : Function.support a =>
    encode_term hp hd hu hq hs hf ht hclass hbound hB lower i.val i.property
  choose code inj using box_encode hq hsq hp hd
  let e : Function.support a → Σ n : ℕ, Codes q (delta w).toNat m n := fun i =>
    ⟨n i,fun j l => code (n i) (c.val * rows (X i) j l)⟩
  have hinj : Function.Injective e := by
    intro i j hij
    have hrows : rows (X i) = rows (X j) := by
      obtain ⟨e1,e2⟩ := Sigma.mk.inj hij
      have hgen (p r : ℕ) (eq : p = r) (x z : F)
          (hp' : Box R S p x) (hr' : Box R S r z)
          (h : HEq (code p x) (code r z)) : x = z := by
        subst r
        exact inj p x z hp' hr' (eq_of_heq h)
      ext l t
      apply mul_left_cancel₀ c.ne_zero
      apply hgen _ _ e1 _ _ (hx i l t) (hx j l t)
      have hcode (p r : ℕ) (f : Codes q (delta w).toNat m p) (g : Codes q (delta w).toNat m r)
          (h : p = r) (he' : HEq f g) : HEq (f l t) (g l t) := by
        subst r; rw [eq_of_heq he']
      exact hcode _ _ _ _ e1 e2
    apply Subtype.ext
    apply rep_unique (a := y i) (b := y j)
    rw [← he,← he]
    apply Matrix.ext
    intro l k
    exact congrArg φ (congrFun (congrFun hrows l) k)
  have hσ : (m : ℝ) < s.re + (m : ℝ) / 2 := by linarith
  have hC' : 0 ≤ (q : ℝ) ^ (((volumeDeg v w g + 2 * delta w * m * B - 2 * D : ℤ) : ℝ) *
          (s.re + (m : ℝ) / 2)) * C := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC
  exact shell_test hq (d := (delta w).toNat) (by have hw : 0 < delta w := hd; omega) hm hC' hσ a e hinj hn

end
end GlobalSeries

namespace GlobalSeries
open AdelicHN IsDedekindDomain Matrix
open scoped Polynomial Matrix
noncomputable section

variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  [DecidableEq (RatFunc k)] (S : Subring F) [IsDedekindDomain S] [IsFractionRing S F]
  (hS : ∀ x : F, x ∈ S ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x)

set_option maxHeartbeats 450000 in
omit [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] in
include hS in
theorem inf_powers : ∀ I : Ideal S, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = Fintype.card k ^ m := by
  have : IsDiscreteValuationRing (VR k) := discrete_infty k
  have : Infinite (VR k) := infinite_infty k
  let f : VR k →+* S := (algebraMap (VR k) F).codRestrict S
    (fun a => (hS _).mpr isIntegral_algebraMap)
  let _ := f.toAlgebra
  have : IsScalarTower (VR k) S F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure S (VR k) F := by
    refine ⟨Subtype.val_injective,fun {x} => ?_⟩
    rw [← hS]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  have : Infinite (RatFunc k) := Infinite.of_injective _ (IsFractionRing.injective k[X] (RatFunc k))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  have := base_infinite S F
  exact
    (residuePowers (R := VR k) (K := RatFunc k) (F := F) S (fun a => -a.intDegree)
      (fun x hx => by
        obtain ⟨m,he,hm⟩ := infinityPower k x hx
        exact ⟨m,(Ideal.absNorm_eq_natCard _).trans he,hm⟩))


end

lemma central_eq {A : Type} [CommRing A] (m : ℕ) (a b : Aˣ) :
    (pair (central m a) (central m b)).val =
      Matrix.diagonal (fun i : Fin (m+m) => if i.val < m then a.val else b.val) := by
  change block (Matrix.diagonal (fun _ => a.val)) 0 0 (Matrix.diagonal (fun _ => b.val)) = _
  ext i j
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [bll]
    simp [Matrix.diagonal_apply,lo,i.isLt]
  · rw [blh,Matrix.zero_apply,diagonal_apply_ne _ (by
      simp only [lo,hi,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]; omega)]
  · rw [bhl,Matrix.zero_apply,diagonal_apply_ne _ (by
      simp only [lo,hi,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]; omega)]
  · rw [bhh]
    simp only [Matrix.diagonal_apply,hi,Fin.ext_iff,Fin.val_natAdd,add_right_inj,
      Nat.not_lt.mpr (Nat.le_add_right m i.val),ite_false]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem absolute_convergence : (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F] [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (Ainf : Subring F) [IsDedekindDomain Ainf] [IsFractionRing Ainf F],
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  (∀ x : F, x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) →
∀ (m : ℕ), 1 ≤ m →
let q : ℕ := Fintype.card k
let Afin := FunctionField.ringOfIntegers k F
let FinP := IsDedekindDomain.HeightOneSpectrum Afin
let InfP := IsDedekindDomain.HeightOneSpectrum Ainf
let A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
let O_A : Subring A :=
  { carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
    mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
    one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩, add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
    zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
    neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin (m + m)) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let P : Subgroup G := Subgroup.closure { g : G | ∀ i j : Fin (m + m), m ≤ i.1 → j.1 < m → g.val i j = 0 }
let N : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧ (∀ i j : Fin (m + m), i ≠ j → ¬ (i.1 < m ∧ m ≤ j.1) → u.val i j = 0) }
let M : Subgroup G := Subgroup.closure { g : G | (∀ i j : Fin (m + m), (i.1 < m ∧ m ≤ j.1) ∨ (m ≤ i.1 ∧ j.1 < m) → g.val i j = 0) }
let P_F : Subgroup G := P ⊓ G_F
let M_F : Subgroup G := M ⊓ G_F
let N_F : Subgroup N := G_F.comap N.subtype
let resDegFin : FinP → ℕ := fun v => Nat.log q (Nat.card (Afin ⧸ v.asIdeal))
let resDegInf : InfP → ℕ := fun w => Nat.log q (Nat.card (Ainf ⧸ w.asIdeal))
let evalFin : ∀ v : FinP, A →+* v.adicCompletion F := fun v =>
  { toFun := fun a => a.1 v
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let evalInf : ∀ w : InfP, A →+* w.adicCompletion F := fun w =>
  { toFun := fun a => a.2 w
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let adelicNorm : Aˣ → ℝ := fun a =>
  let eFin : FinP → ℤ := fun v =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalFin v).toMonoidHom a).ne_zero))
  let eInf : InfP → ℤ := fun w =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalInf w).toMonoidHom a).ne_zero))
  (q : ℝ) ^ ((∑' v : FinP, (resDegFin v : ℤ) * eFin v) + (∑' w : InfP, (resDegInf w : ℤ) * eInf w))
let blkNorm : M → ℝ := fun x =>
  let d1 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩)
  let d2 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)
  @dite ℝ (IsUnit d1 ∧ IsUnit d2) (Classical.propDecidable _) (fun h => adelicNorm h.1.unit / adelicNorm h.2.unit) (fun _ => (1 : ℝ))
let blkDiag : Aˣ → Aˣ → G := fun z₁ z₂ =>
  Units.mk
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then (z₁ : A) else (z₂ : A)))
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then z₁.inv else z₂.inv))
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.val_inv]
      · simp only [h, ite_false, z₂.val_inv])
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.inv_val]
      · simp only [h, ite_false, z₂.inv_val])
∀ (K : Subgroup G), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
∀ (ω₁ ω₂ : Aˣ →* ℂˣ), (∀ a : Aˣ, ‖(ω₁ a : ℂ)‖ = 1) → (∀ a : Aˣ, ‖(ω₂ a : ℂ)‖ = 1) →
let isCuspSec : (Aˣ →* ℂˣ) → (Aˣ →* ℂˣ) → (G → ℂ) → Prop := fun ψ₁ ψ₂ f =>
  (∀ γ ∈ M_F, ∀ g : G, f (γ * g) = f g) ∧
  (∀ u ∈ N, ∀ g : G, f (u * g) = f g) ∧
  (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
  (∀ z₁ z₂ : Aˣ, ∀ g : G, f (blkDiag z₁ z₂ * g) = (ψ₁ z₁ : ℂ) * (ψ₂ z₂ : ℂ) * f g) ∧
  (∀ (r : ℕ) (side : Bool), 1 ≤ r → r < m →
    let shift : ℕ := if side then m else 0
    let Nr : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧
      (∀ i j : Fin (m + m), i ≠ j → ¬ (shift ≤ i.1 ∧ i.1 < shift + r ∧ shift + r ≤ j.1 ∧ j.1 < shift + m) → u.val i j = 0) }
    let NrF : Subgroup Nr := G_F.comap Nr.subtype
    ∀ g : G,
      let Hg : Subgroup Nr := NrF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap Nr.subtype)
      ∀ S : Finset (Nr ⧸ Hg), (∀ x : Nr ⧸ Hg, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
let twist : (G → ℂ) → ℂ → G → ℂ := fun f s g =>
  @dite ℂ (∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1) (Classical.propDecidable _)
    (fun h => ((blkNorm (Classical.choose h) : ℂ) ^ (s + ((m : ℂ) / 2))) * f g)
    (fun _ => 0)
∀ f : G → ℂ, (isCuspSec ω₁ ω₂ f ∨ isCuspSec ω₂ ω₁ f) →
    ∀ s : ℂ, ((m : ℝ) / 2) < s.re → ∀ g : G,
      Summable (fun γ : G_F ⧸ (P_F.subgroupOf G_F) => twist f s (((Quotient.out γ).1)⁻¹ * g))) := by
  intro k _ _ F _ _ _ _ _ _ S _ _ dec hS m hm q R FinP InfP A O G K0
    φ Γ P N M P_F M_F N_F v w evalFin evalInf adelicNorm blkNorm blkDiag K _ hK
    ω₁ ω₂ hω₁ hω₂ isCuspSec twist f hf s hs g
  have hq : 1 < q := Fintype.one_lt_card (α := k)
  have : Infinite F := Infinite.of_injective _ (FunctionField.algebraMap_injective k F)
  have := infFinite S hS
  have data (χ ψ : Aˣ →* ℂˣ) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hψ : ∀ a, ‖(ψ a : ℂ)‖ = 1)
      (hh : isCuspSec χ ψ f) : SectionData φ K f := by
    refine ⟨hh.1,hh.2.1,hh.2.2.1,?_,hh.2.2.2.2⟩
    intro a b x
    have e : pair (central m a) (central m b) = blkDiag a b := Units.ext (central_eq m a b)
    rw [e,hh.2.2.2.1,norm_mul,norm_mul,hχ,hψ,one_mul,one_mul]
  have sec := hf.elim (data _ _ hω₁ hω₂) (data _ _ hω₂ hω₁)
  have normdet (a : H m A) : adelicNorm (GeneralLinearGroup.det a) =
      (q : ℝ) ^ volumeDeg v w a := by
    dsimp only [adelicNorm]
    simp only [WithZero.toAdd_unzero_eq_log]
    rfl
  have blocknorm (x : M) (a b : H m A) (he : x.val = pair a b) :
      blkNorm x = (q : ℝ) ^ (volumeDeg v w a - volumeDeg v w b) := by
    have h₁ : (Matrix.of fun i j : Fin m => x.val.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩) = a.val := by
      apply Matrix.ext
      intro i j
      rw [he]
      exact bll a.val 0 0 b.val i j
    have h₂ : (Matrix.of fun i j : Fin m => x.val.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩) = b.val := by
      apply Matrix.ext
      intro i j
      rw [he]
      exact bhh a.val 0 0 b.val i j
    have hh : IsUnit a.val.det ∧ IsUnit b.val.det :=
      ⟨(GeneralLinearGroup.det a).isUnit,(GeneralLinearGroup.det b).isUnit⟩
    dsimp only [blkNorm]
    rw [h₁,h₂,dite_eq_left hh]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hq).ne'
    rw [show hh.1.unit = GeneralLinearGroup.det a from Units.ext rfl,
      show hh.2.unit = GeneralLinearGroup.det b from Units.ext rfl,
      normdet,normdet,zpow_sub₀ hq']
  have ht : TwistData v w q s f (twist f s) := by
    intro y hy
    dsimp only [twist] at hy ⊢
    split
    next h =>
      obtain ⟨u,k₁,e⟩ := Classical.choose_spec h
      obtain ⟨a,b,he⟩ := levi_split (show (Classical.choose h).val ∈ Levi m A from
        (Classical.choose h).property)
      rw [he] at e
      refine ⟨a,b,u.val,k₁.val,u.property,k₁.property,e,?_⟩
      rw [blocknorm _ a b he]
    next h => exact (hy (dite_eq_right h)).elim
  exact converges (principal_zero k F S hS) (weight_pos k F S hS) hq
    (fin_residues k F) (inf_powers k F S hS) (polynomial_part k F S hS) hm hK sec hs ht g

end GlobalSeries
