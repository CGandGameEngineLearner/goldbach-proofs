import Mathlib
import Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa.Geometry
import Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization

/- Correct a decomposition using Lang's equation in the intersection
of the integral subgroup with its conjugate. For Iwasawa decomposition
a calculation over the residue field first gives a fixed representative.
Uniqueness of the opposite unipotent factor then gives a fixed lift. -/

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY

variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {R : Subgroup (M (PowerSeries K) n)ˣ}

/-- Both an element and its conjugate by the diagonal powers are integral. -/
def JointIntegral (S : Set (MvPolynomial (Bi n) ℤ)) (A : Subfield E)
    (O : ValuationSubring E) (t : E) (v : Fin n → ℤ) (x : (M E n)ˣ) : Prop :=
  ICv.good S x ∧ (∀ i j, x.val i j ∈ A) ∧ (∀ i j, x.inv i j ∈ A) ∧
  (∀ i j, x.val i j ∈ O ∧ x.inv i j ∈ O) ∧
  ∀ i j, t ^ (v i - v j) * x.val i j ∈ O ∧ t ^ (v i - v j) * x.inv i j ∈ O

variable (O : ValuationSubring E) (W : PowerSeries K →+* E)
  (hi : Function.Injective W)
  (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
  {t : E} (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O) (h2 : t / W PowerSeries.X ∈ O)

lemma series_intertwine (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z)) (a : (M (PowerSeries K) n)ˣ) :
    twistMap σ θ (ICv.mp W a) = ICv.mp W (seriesAction σ f a) := by
  apply Units.ext
  apply Matrix.ext
  exact fun i j => hw (a.val (σ.symm i) (σ.symm j))

include hi hO ht h1 h2

lemma joint_iff (v : Fin n → ℤ) (hR : ∀ x, x ∈ R ↔ ICv.good S x)
    (a : (M (PowerSeries K) n)ˣ) :
    JointIntegral S (Subfield.closure (Set.range W)) O t v (ICv.mp W a) ↔
      a ∈ seriesGroup R v := by
  have hw (u : PowerSeries K) : W u ∈ Subfield.closure (Set.range W) :=
    Subfield.subset_closure ⟨u,rfl⟩
  rw [mem_seriesGroup,hR,seriesOrder_iff O W hi hO ht h1 h2,
    seriesOrder_iff O W hi hO ht h1 h2]
  constructor
  · rintro ⟨hg,_,_,_,hs⟩
    exact ⟨(reflect_good W hi _).mp hg,fun i j => (hs i j).1,fun i j => (hs i j).2⟩
  · rintro ⟨hg,hv,hi'⟩
    exact ⟨ICv.go W hg,fun i j => hw (a.val i j),fun i j => hw (a.inv i j),
      fun i j => ⟨series_integral O W hO (a.val i j),series_integral O W hO (a.inv i j)⟩,
      fun i j => ⟨hv i j,hi' i j⟩⟩

lemma joint_lift (v : Fin n → ℤ) (hR : ∀ x, x ∈ R ↔ ICv.good S x)
    {d : (M E n)ˣ} (hd : JointIntegral S (Subfield.closure (Set.range W)) O t v d) :
    ∃ a ∈ seriesGroup R v, ICv.mp W a = d := by
  obtain ⟨a,ha,_⟩ := lift_integral O W hi hO d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
  exact ⟨a,(joint_iff O W hi hO ht h1 h2 v hR _).mp (ha.symm ▸ hd),ha⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K : Type} [Field K] {n : ℕ} {v : Fin n → ℤ}
  {R : Subgroup (M (PowerSeries K) n)ˣ}

abbrev seriesCut (K : Type) [Field K] (m : ℕ) :=
  Ideal.Quotient.mk (Ideal.span ({(PowerSeries.X : PowerSeries K)^m} : Set (PowerSeries K)))

lemma seriesCut_coeff {d : ℕ} {x y : PowerSeries K}
    (h : seriesCut K (d+1) x = seriesCut K (d+1) y) :
    PowerSeries.coeff d x = PowerSeries.coeff d y := by
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have he := PowerSeries.X_pow_dvd_iff.mp hd d (Nat.lt_succ_self d)
  rwa [map_sub,sub_eq_zero] at he

lemma seriesOrder.closed {x : (M (PowerSeries K) n)ˣ}
    (hx : ∀ d : ℕ, ∃ y : (M (PowerSeries K) n)ˣ, seriesOrder v y.val ∧
      ICv.mp (seriesCut K (d+1)) x = ICv.mp (seriesCut K (d+1)) y) :
    seriesOrder v x.val := by
  intro i j d hd
  obtain ⟨y,hy,he⟩ := hx d
  have hm : seriesCut K (d+1) (x.val i j) = seriesCut K (d+1) (y.val i j) :=
    congrArg (fun a => a.val i j) he
  exact (seriesCut_coeff hm).trans (hy i j d hd)

lemma series_closed {S : Set (MvPolynomial (Bi n) ℤ)}
    (hR : ∀ x, x ∈ R ↔ ICv.good S x) (v : Fin n → ℤ)
    (x : (M (PowerSeries K) n)ˣ)
    (hx : ∀ d : ℕ, ∃ y ∈ seriesGroup R v,
      ICv.mp (seriesCut K (d+1)) x = ICv.mp (seriesCut K (d+1)) y) :
    x ∈ seriesGroup R v := by
  choose y hy he using hx
  refine mem_seriesGroup.mpr ⟨(hR x).mpr ?_,?_,?_⟩
  · intro f hf
    apply PowerSeries.ext
    intro d
    apply seriesCut_coeff (d:=d)
    rw [ICv.evmap,he,←ICv.evmap,((hR _).mp (mem_seriesGroup.mp (hy d)).1) f hf]
  · exact seriesOrder.closed fun d => ⟨_,(mem_seriesGroup.mp (hy d)).2.1,he d⟩
  · apply seriesOrder.closed (x:=x⁻¹)
    intro d
    refine ⟨(y d)⁻¹,(mem_seriesGroup.mp (hy d)).2.2,?_⟩
    rw [map_inv,map_inv,he]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K : Type} [Field K] {n : ℕ} {v : Fin n → ℤ}
  {R : Subgroup (M (PowerSeries K) n)ˣ} {Y : Subgroup (M K n)ˣ}
  {S : Set (MvPolynomial (Bi n) ℤ)}

lemma seriesOrder.constCoeff {x : M (PowerSeries K) n} (hx : seriesOrder v x) :
    High v 0 (PowerSeries.constantCoeff.mapMatrix x) := by
  intro i j h
  change PowerSeries.constantCoeff (x i j) = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hx i j 0 (by omega)

lemma seriesOrder.constant {x : M K n} (hx : High v 0 x) :
    seriesOrder v (PowerSeries.C.mapMatrix x) := by
  intro i j d hd
  change PowerSeries.coeff d (PowerSeries.C (x i j)) = 0
  rw [hx _ _ (by omega),map_zero,map_zero]

lemma series_reduce (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hR : ∀ x, x ∈ R ↔ ICv.good S x) {x : (M (PowerSeries K) n)ˣ}
    (hx : x ∈ seriesGroup R v) :
    ICv.mp PowerSeries.constantCoeff x ∈ parabolic Y v := by
  obtain ⟨hr,h,_⟩ := mem_seriesGroup.mp hx
  exact mem_parabolic.mpr ⟨(hY _).mpr (ICv.go _ ((hR _).mp hr)),h.constCoeff⟩

lemma series_constant (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hR : ∀ x, x ∈ R ↔ ICv.good S x) (v : Fin n → ℤ)
    (x : (M K n)ˣ) (hx : x ∈ parabolic Y v) :
    ICv.mp PowerSeries.C x ∈ seriesGroup R v := by
  obtain ⟨hy,h⟩ := mem_parabolic.mp hx
  have hi := (mem_parabolic.mp ((parabolic Y v).inv_mem hx)).2
  exact mem_seriesGroup.mpr
    ⟨(hR _).mpr (ICv.go _ ((hY _).mp hy)),seriesOrder.constant h,seriesOrder.constant hi⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY

variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}

def SeriesSolver (σ : Equiv.Perm (Fin n)) (f : K →+* K) : Prop :=
  ∀ (T : Set (MvPolynomial (Bi n) ℤ)) (H : Subgroup (M K n)ˣ)
    (A : Subgroup (M (PowerSeries K) n)ˣ),
    (∀ p q, vanish H (p*q) → vanish H p ∨ vanish H q) →
    (∀ x, x ∈ H ↔ ICv.good T x) →
    (∀ x ∈ H, twistMap σ f x ∈ H) →
    (∀ (c : K) x, x ∈ A → ICv.mp (PowerSeries.rescale c) x ∈ A) →
    (∀ x ∈ A, seriesAction σ f x ∈ A) →
    (∀ x, (∀ d : ℕ, ∃ y ∈ A,
      ICv.mp (seriesCut K (d+1)) x = ICv.mp (seriesCut K (d+1)) y) → x ∈ A) →
    (∀ x ∈ H, ICv.mp PowerSeries.C x ∈ A) →
    ∀ d ∈ A, ICv.mp PowerSeries.constantCoeff d ∈ H →
      ∃ a ∈ A, seriesAction σ f a = a * d

theorem intersection_lang_of_solver [IsAlgClosed K]
    (O : ValuationSubring E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    {t : E} (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O) (h2 : t / W PowerSeries.X ∈ O)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (solve : SeriesSolver σ f) (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hv : ∀ i, v (σ i) = v i)
    (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ p q, vanish (parabolic Y v) (p*q) →
      vanish (parabolic Y v) p ∨ vanish (parabolic Y v) q)
    (d : (M E n)ˣ) (hd : JointIntegral S (Subfield.closure (Set.range W)) O t v d) :
    ∃ a, JointIntegral S (Subfield.closure (Set.range W)) O t v a ∧ twistMap σ θ a = a*d := by
  obtain ⟨R,hR⟩ := series_ring hY
  obtain ⟨b,hb,eb⟩ := joint_lift O W hi hO ht h1 h2 v hR hd
  obtain ⟨a,ha,ea⟩ := solve (parabolicEquations S v) (parabolic Y v) (seriesGroup R v)
    hp (parabolic_good hY v) (parabolic_twist hY v σ hv hs f) (series_rescale hR v)
    (series_twist hY hR v σ hv hs f) (series_closed hR v) (series_constant hY hR v)
    b hb (series_reduce hY hR hb)
  refine ⟨ICv.mp W a,(joint_iff O W hi hO ht h1 h2 v hR a).mpr ha,?_⟩
  rw [series_intertwine W σ θ f hw,ea,map_mul,eb]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}

lemma prime_vanishing (H : Subgroup (M K n)ˣ)
    (hp : ∀ p q, vanish H (p*q) → vanish H p ∨ vanish H q) :
    (EnvB.vanI (EnvB.pts H)).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro h
    have e : (1 : MvPolynomial (Bi n) K) ∈ EnvB.vanI (EnvB.pts H) := by rw [h];trivial
    have h1 := EnvB.memI.mp e 1 H.one_mem
    rw [map_one] at h1
    exact one_ne_zero h1
  · intro p q he
    simp only [EnvB.memI,MvPolynomial.aeval_eq_eval] at he ⊢
    exact hp p q he

lemma series_solver [IsAlgClosed K] (σ : Equiv.Perm (Fin n))
    (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m) :
    SeriesSolver σ (iterateFrobenius K p m) := by
  intro T H A hp hH hc hs hf hl hb d hd hd0
  letI : (EnvB.vanI (EnvB.pts H)).IsPrime := prime_vanishing H hp
  exact ITw.seriesLang (S:=T) (H:=H) (A:=A) hH σ p m hq hc hs hf hl hb d hd hd0

theorem intersection_lang [IsAlgClosed K]
    (O : ValuationSubring E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    {t : E} (ht : t ≠ 0) (h1 : W PowerSeries.X / t ∈ O) (h2 : t / W PowerSeries.X ∈ O)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map (iterateFrobenius K p m) z))
    (hv : ∀ i, v (σ i) = v i)
    (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ p q, vanish (parabolic Y v) (p*q) →
      vanish (parabolic Y v) p ∨ vanish (parabolic Y v) q)
    (d : (M E n)ˣ) (hd : JointIntegral S (Subfield.closure (Set.range W)) O t v d) :
    ∃ a, JointIntegral S (Subfield.closure (Set.range W)) O t v a ∧ twistMap σ θ a = a*d :=
  intersection_lang_of_solver O W hi hO ht h1 h2 v σ θ _ (series_solver σ p m hq)
    hw hv hY hs hp d hd

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K B : Type} [Field K] [Field B] {n r : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}
  {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)}

lemma descend_parabolic_prime [IsAlgClosed K] [IsAlgClosed B] (α : K →+* B)
    (hG : model G w D) (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (hY : ∀ x, x ∈ Y ↔ ICv.good S x) (b : Lattice r) :
    ∀ f g, vanish (parabolic Y (grade w b)) (f*g) →
      vanish (parabolic Y (grade w b)) f ∨ vanish (parabolic Y (grade w b)) g := by
  let v := grade w b
  letI : (EnvB.vanI (EnvB.pts (parabolic G v))).IsPrime :=
    prime_vanishing _ (parabolic_prime hG b)
  have hp := ITw.primeK α (parabolic_good hg v) (parabolic_good hY v)
  have h (f : MvPolynomial (Bi n) K) :
      f ∈ EnvB.vanI (EnvB.pts (parabolic Y v)) ↔ vanish (parabolic Y v) f := by
    simp only [EnvB.memI,MvPolynomial.aeval_eq_eval] <;> rfl
  intro f g hfg
  exact (hp.mem_or_mem ((h (f*g)).mpr hfg)).imp (h f).mp (h g).mp

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ} {v : Fin n → ℤ}
  {x u k : (M E n)ˣ} {y : (M (PowerSeries K) n)ˣ}

lemma twist_high (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hv : ∀ i, v (σ i) = v i) (hu : High v 0 u.val) :
    High v 0 (twistMap σ θ u).val := by
  intro i j h
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  rw [hv,hv] at h
  rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hu _ _ h,map_zero]

lemma defect_high (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hv : ∀ i, v (σ i) = v i) (he : x = u*k)
    (hu : High v 0 u.val) (hf : twistMap σ θ x = x) :
    High v 0 (twistMap σ θ k * k⁻¹).val := by
  have hm : twistMap σ θ u * twistMap σ θ k = u*k := by rw [←map_mul,←he,hf]
  have hd : twistMap σ θ k * k⁻¹ = (twistMap σ θ u)⁻¹ * u := by
    calc
      _ = (twistMap σ θ u)⁻¹ * (twistMap σ θ u * twistMap σ θ k) * k⁻¹ := by
        rw [inv_mul_cancel_left]
      _ = _ := by rw [hm,mul_assoc,mul_inv_cancel_right]
  rw [hd]
  exact high_product (high_inverse (twist_high σ θ hv hu)) hu

lemma reduce_high_series (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hy : High v 0 (ICv.mp W y).val) :
    High v 0 (ICv.mp PowerSeries.constantCoeff y).val := by
  intro i j h
  have he : y.val i j = 0 := hi ((hy i j h).trans (map_zero W).symm)
  change PowerSeries.constantCoeff (y.val i j) = 0
  rw [he,map_zero]

lemma reduce_twist_series (σ : Equiv.Perm (Fin n)) (f : K →+* K)
    (y : (M (PowerSeries K) n)ˣ) :
    twistMap σ f (ICv.mp PowerSeries.constantCoeff y) =
      ICv.mp PowerSeries.constantCoeff (seriesAction σ f y) := by
  apply series_intertwine
  intro z
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map]

lemma residue_defect (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hv : ∀ i, v (σ i) = v i) (he : x = u*k)
    (hu : High v 0 u.val) (hf : twistMap σ θ x = x) (hy : ICv.mp W y = k) :
    High v 0 (twistMap σ f (ICv.mp PowerSeries.constantCoeff y) *
      (ICv.mp PowerSeries.constantCoeff y)⁻¹).val := by
  rw [reduce_twist_series,←map_inv,←map_mul]
  apply reduce_high_series W hi
  rw [map_mul,map_inv,←series_intertwine W σ θ f hw,hy]
  exact defect_high σ θ hv he hu hf

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}

def ConstantSolver (σ : Equiv.Perm (Fin n)) (f : K →+* K) : Prop :=
  ∀ (T : Set (MvPolynomial (Bi n) ℤ)) (H : Subgroup (M K n)ˣ),
    (∀ p q, vanish H (p*q) → vanish H p ∨ vanish H q) →
    (∀ x, x ∈ H ↔ ICv.good T x) →
    (∀ x ∈ H, twistMap σ f x ∈ H) →
    ∀ d ∈ H, ∃ a ∈ H, twistMap σ f a = a * d

lemma adjust_residue (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (f : K →+* K)
    (solve : ConstantSolver σ f) (hv : ∀ i, v (σ i) = v i)
    (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ p q, vanish (parabolic Y v) (p*q) →
      vanish (parabolic Y v) p ∨ vanish (parabolic Y v) q)
    (r : (M K n)ˣ) (hr : r ∈ Y) (hd : High v 0 (twistMap σ f r * r⁻¹).val) :
    ∃ b ∈ Y, twistMap σ f b = b ∧ r * b⁻¹ ∈ parabolic Y v := by
  have ht : twistMap σ f r ∈ Y := by
    have h0 : r ∈ parabolic Y (fun _ => 0) :=
      mem_parabolic.mpr ⟨hr,fun i j h => by change (0 : ℤ) - 0 < 0 at h; omega⟩
    exact (mem_parabolic.mp (parabolic_twist hY (fun _ => 0) σ (fun _ => rfl) hs f r h0)).1
  have hp' : twistMap σ f r * r⁻¹ ∈ parabolic Y v :=
    mem_parabolic.mpr ⟨Y.mul_mem ht (Y.inv_mem hr),hd⟩
  obtain ⟨a,ha,ea⟩ := solve _ _ hp (parabolic_good hY v) (parabolic_twist hY v σ hv hs f)
    _ ((parabolic Y v).inv_mem hp')
  refine ⟨a*r,Y.mul_mem (mem_parabolic.mp ha).1 hr,?_,?_⟩
  · rw [map_mul,ea,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
  · rw [mul_inv_rev,mul_inv_cancel_left]
    exact (parabolic Y v).inv_mem ha

lemma remainder_series [IsAlgClosed K] (W : PowerSeries K →+* E)
    (v : Fin n → ℤ) (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    {k : (M E n)ˣ} {y : (M (PowerSeries K) n)ˣ} (hy : ICv.mp W y = k)
    (hyg : ICv.good S y) {b : (M K n)ˣ} (hb : b ∈ Y)
    (hr : ICv.mp PowerSeries.constantCoeff y * b⁻¹ ∈ parabolic Y v) :
    ∃ a : (M (PowerSeries K) n)ˣ, ICv.good S a ∧
      ICv.mp W a = k * (ICv.mp (W.comp PowerSeries.C) b)⁻¹ ∧
      High v 0 (ICv.mp PowerSeries.constantCoeff a).val := by
  obtain ⟨R,hR⟩ := series_ring hY
  let c : (M (PowerSeries K) n)ˣ := ICv.mp PowerSeries.C b
  have hcg := ICv.go (S:=S) (x:=b) (PowerSeries.C (R:=K)) ((hY b).mp hb)
  have hc : c ∈ R := (hR (ICv.mp (PowerSeries.C (R:=K)) b)).mpr hcg
  have hc0 : ICv.mp PowerSeries.constantCoeff c = b := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change PowerSeries.constantCoeff (PowerSeries.C (b.val i j)) = b.val i j
    exact PowerSeries.constantCoeff_C _
  have hcw : ICv.mp W c = ICv.mp (W.comp PowerSeries.C) b := by
    apply Units.ext
    apply Matrix.ext
    exact fun _ _ => rfl
  refine ⟨y*c⁻¹,(hR (y*c⁻¹)).mp (R.mul_mem ((hR y).mpr hyg) (R.inv_mem hc)),?_,?_⟩
  · rw [map_mul,map_inv,hy,hcw]
  · rw [map_mul,map_inv,hc0]
    exact (mem_parabolic.mp hr).2

theorem fixed_remainder_of_solver [IsAlgClosed K]
    (O : ValuationSubring E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (solve : ConstantSolver σ f) (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hv : ∀ i, v (σ i) = v i) (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ p q, vanish (parabolic Y v) (p*q) →
      vanish (parabolic Y v) p ∨ vanish (parabolic Y v) q)
    {x u k : (M E n)ˣ} (he : x = u*k) (hu : High v 0 u.val)
    (hf : twistMap σ θ x = x) (hk : ICv.good S k)
    (ha : ∀ i j, k.val i j ∈ Subfield.closure (Set.range W))
    (hb : ∀ i j, k.inv i j ∈ Subfield.closure (Set.range W)) (hc : IsIntMat O k) :
    ∃ b ∈ Y, twistMap σ f b = b ∧ ∃ a : (M (PowerSeries K) n)ˣ, ICv.good S a ∧
      ICv.mp W a = k * (ICv.mp (W.comp PowerSeries.C) b)⁻¹ ∧
      High v 0 (ICv.mp PowerSeries.constantCoeff a).val := by
  obtain ⟨y,hy,hyg⟩ := lift_integral O W hi hO k hk ha hb hc
  have hd := residue_defect W hi σ θ f hw hv he hu hf hy
  have hr := (hY _).mpr (ICv.go PowerSeries.constantCoeff hyg)
  obtain ⟨b,hb',eb,hr'⟩ := adjust_residue v σ f solve hv hY hs hp _ hr hd
  exact ⟨b,hb',eb,remainder_series W v hY hy hyg hb' hr'⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}

lemma constant_solver [IsAlgClosed K] (σ : Equiv.Perm (Fin n))
    (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m) :
    ConstantSolver σ (iterateFrobenius K p m) := by
  intro T H hp hH hc d hd
  letI : (EnvB.vanI (EnvB.pts H)).IsPrime := prime_vanishing H hp
  exact ITw.langC (S:=T) (H:=H) hH p m hq σ hc d hd

theorem fixed_remainder [IsAlgClosed K]
    (O : ValuationSubring E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (p m : ℕ) [ExpChar K p] (hq : 1 < p ^ m)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map (iterateFrobenius K p m) z))
    (hv : ∀ i, v (σ i) = v i) (hY : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ p q, vanish (parabolic Y v) (p*q) →
      vanish (parabolic Y v) p ∨ vanish (parabolic Y v) q)
    {x u k : (M E n)ˣ} (he : x = u*k) (hu : High v 0 u.val)
    (hf : twistMap σ θ x = x) (hk : ICv.good S k)
    (ha : ∀ i j, k.val i j ∈ Subfield.closure (Set.range W))
    (hb : ∀ i j, k.inv i j ∈ Subfield.closure (Set.range W)) (hc : IsIntMat O k) :
    ∃ b ∈ Y, twistMap σ (iterateFrobenius K p m) b = b ∧ ∃ a : (M (PowerSeries K) n)ˣ, ICv.good S a ∧
      ICv.mp W a = k * (ICv.mp (W.comp PowerSeries.C) b)⁻¹ ∧
      High v 0 (ICv.mp PowerSeries.constantCoeff a).val :=
  fixed_remainder_of_solver O W hi hO v σ θ _ (constant_solver σ p m hq) hw hv hY hs hp
    he hu hf hk ha hb hc

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

variable {Q : Subgroup (M E n)ˣ} {O : ValuationSubring E} {A : Subfield E}
    {e : Lattice r} {t : Eˣ}

lemma grade_opposite (w : Fin n → Lattice r) (e : Lattice r) :
    grade w (-e) = -grade w e := by
  funext i
  simp only [grade,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

lemma power_entry (w : Fin n → Lattice r) (e : Lattice r) (t : Eˣ)
    (x : (M E n)ˣ) (i j : Fin n) :
    ((diagUnit w e t)⁻¹*x*diagUnit w e t).val i j =
      t.val ^ (grade w (-e) i - grade w (-e) j) * x.val i j := by
  have hi : (diagUnit w e t)⁻¹ = diagUnit w e t⁻¹ := Units.ext rfl
  rw [Units.val_mul,Units.val_mul,hi,diag_val,diag_val,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Units.val_inv_eq_inv_val,inv_zpow,grade_opposite]
  simp only [Pi.neg_apply,sub_neg_eq_add,zpow_add₀ t.ne_zero,zpow_neg]
  rw [mul_right_comm]

lemma joint_geoK (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (ht : t.val ∈ A) (hg : diagUnit w e t ∈ Q) (x : (M E n)ˣ) :
    JointIntegral S A O t.val (grade w (-e)) x ↔
      x ∈ geoK Q A O ∧ (diagUnit w e t)⁻¹*x*diagUnit w e t ∈ geoK Q A O := by
  let z := diagUnit w e t
  have ha := over_diag w e ht
  have he : ((z⁻¹*x*z)⁻¹) = z⁻¹*x⁻¹*z := by
    rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have hi : IsIntMat O (z⁻¹*x*z) ↔
      ∀ i j, t.val ^ (grade w (-e) i - grade w (-e) j) * x.val i j ∈ O ∧
        t.val ^ (grade w (-e) i - grade w (-e) j) * x.inv i j ∈ O := by
    unfold IsIntMat
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    change ((z⁻¹*x*z).val i j ∈ O ∧ ((z⁻¹*x*z)⁻¹).val i j ∈ O) ↔ _
    rw [he]
    dsimp only [z]
    rw [power_entry,power_entry]
    rfl
  constructor
  · rintro ⟨hx,hx',_,hc,h⟩
    have hx0 : Over A x := hx'
    have hx1 := (hq _).mpr hx
    exact ⟨⟨hx1,hx',hc⟩,Q.mul_mem (Q.mul_mem (Q.inv_mem hg) hx1) hg,
      (ha.inv.mul hx0).mul ha,hi.mpr h⟩
  rintro ⟨hx,hy⟩
  exact ⟨(hq _).mp hx.1,hx.2.1,hx.2.1.inv,hx.2.2,hi.mp hy.2.2⟩

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}
  {Q : Subgroup (M E n)ˣ} {v : Fin n → ℤ}
  {A : Subfield E} {O : ValuationSubring E}

lemma twist_lower (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hv : ∀ i, v (σ i) = v i) {z : (M E n)ˣ} (hl : Lower v z.val) :
    Lower v (twistMap σ θ z).val := by
  intro i j h
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  rw [hv,hv] at h
  rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hl _ _ h]
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

lemma lower_fixed (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hv : ∀ i, v (σ i) = v i) {x p z : (M E n)ˣ}
    (he : x = p*z) (hp : High v 0 p.val) (hl : Lower v z.val)
    (hf : twistMap σ θ x = x) : twistMap σ θ z = z := by
  apply Units.ext
  apply (twist_lower σ θ hv hl).unique hl
  rw [Matrix.inv_eq_right_inv z.val_inv]
  exact defect_high σ θ hv he hp hf

lemma series_constant_geo (W : PowerSeries K →+* E) (ho : ∀ z, W z ∈ O)
    (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    {b : (M K n)ˣ} (hb : b ∈ Y) :
    ICv.mp (W.comp PowerSeries.C) b ∈ geoK Q (Subfield.closure (Set.range W)) O := by
  refine ⟨(hq _).mpr (ICv.go _ ((hy _).mp hb)),?_,?_⟩
  · intro i j
    exact Subfield.subset_closure ⟨PowerSeries.C (b.val i j),rfl⟩
  · exact fun i j => ⟨ho (PowerSeries.C (b.val i j)),ho (PowerSeries.C (b.inv i j))⟩

lemma series_constant_fixed (W : PowerSeries K →+* E)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    {b : (M K n)ˣ} (hb : twistMap σ f b = b) :
    twistMap σ θ (ICv.mp (W.comp PowerSeries.C) b) = ICv.mp (W.comp PowerSeries.C) b := by
  have hc (a : K) : θ (W (PowerSeries.C a)) = W (PowerSeries.C (f a)) := by
    rw [hw,PowerSeries.map_C]
  have he : twistMap σ θ (ICv.mp (W.comp PowerSeries.C) b) =
      ICv.mp (W.comp PowerSeries.C) (twistMap σ f b) :=
    Units.ext (Matrix.ext fun i j => hc (b.val (σ.symm i) (σ.symm j)))
  rw [he,hb]

lemma iwa_join (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hv : ∀ i, v (σ i) = v i) {x u k b p z : (M E n)ˣ}
    (he : x = u*k) (hu : High v 0 u.val) (hqU : u ∈ Q) (hf : twistMap σ θ x = x)
    (hb : b ∈ geoK Q A O) (hbf : twistMap σ θ b = b)
    (hp : p ∈ Q) (hz : z ∈ geoK Q A O) (ht : High v 0 p.val) (hl : Lower v z.val)
    (hg : k*b⁻¹ = p*z) :
    ∃ a ∈ Q, ∃ r ∈ geoK Q A O, x = a*r ∧ High v 0 a.val ∧ twistMap σ θ r = r := by
  have hex : x*b⁻¹ = (u*p)*z := by rw [he,mul_assoc,hg,←mul_assoc]
  have hfx : twistMap σ θ (x*b⁻¹) = x*b⁻¹ := by rw [map_mul,map_inv,hf,hbf]
  have hh := high_product hu ht
  have hzf := lower_fixed σ θ hv hex hh hl hfx
  refine ⟨u*p,Q.mul_mem hqU hp,z*b,(geoK Q A O).mul_mem hz hb,?_,hh,?_⟩
  · rw [←mul_assoc,←hex,inv_mul_cancel_right]
  · rw [map_mul,hzf,hbf]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN LiuWeyl.WC
variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}
  {Q : Subgroup (M E n)ˣ} {v : Fin n → ℤ}

lemma series_minor_unit {y : (M (PowerSeries K) n)ˣ}
    (hh : High v 0 (ICv.mp PowerSeries.constantCoeff y).val) :
    IsUnit (WN.minor v y.val) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_minor]
  exact hh.minor_unit (ICv.mp PowerSeries.constantCoeff y).isUnit

lemma series_peak [Algebra K E] (Y : Subgroup (M K n)ˣ) (O : ValuationSubring E)
    (W : PowerSeries K →+* E) (ho : ∀ z, W z ∈ O)
    (hw : ∀ c, W (PowerSeries.C c) = algebraMap K E c)
    (y : (M (PowerSeries K) n)ˣ) (hh : High v 0 (ICv.mp PowerSeries.constantCoeff y).val) :
    OpenCell v (ICv.mp W y).val ∧ RightPeak Y v O (ICv.mp W y).val := by
  have hm := series_minor_unit hh
  constructor
  · apply minor_ne.mp
    change WN.minor v (y.val.map W) ≠ 0
    rw [←map_minor]
    exact (hm.map W).ne_zero
  · intro z _
    obtain ⟨s,hs⟩ := hm.exists_left_inv
    let e := WN.minor v (y.val * z.map PowerSeries.C)
    refine ⟨⟨W (e*s),ho _⟩,?_⟩
    have he : W (e*s*WN.minor v y.val) = W e := by rw [mul_assoc,hs,mul_one]
    have hz : (z.map PowerSeries.C).map W = z.map (algebraMap K E) :=
      Matrix.ext fun i j => hw (z i j)
    rw [map_mul,map_minor W v y.val] at he
    unfold e at he
    rw [map_minor,Matrix.map_mul,hz] at he
    exact he

lemma series_peak_gauss [IsAlgClosed K] (O : ValuationSubring E)
    (W : PowerSeries K →+* E) (ho : ∀ z, W z ∈ O)
    (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hw : co (mats Y) v) (hb : Bruhat (mats Y) v)
    (y : (M (PowerSeries K) n)ˣ) (hg : ICv.good S y)
    (hh : High v 0 (ICv.mp PowerSeries.constantCoeff y).val) :
    ∃ p ∈ Q, ∃ u ∈ geoK Q (Subfield.closure (Set.range W)) O,
      High v 0 p.val ∧ Lower v u.val ∧ ICv.mp W y = p*u := by
  let A := Subfield.closure (Set.range W)
  let j := W.codRestrict A (fun z => Subfield.subset_closure ⟨z,rfl⟩)
  letI := (j.comp PowerSeries.C).toAlgebra
  let V := O.comap A.subtype
  have hj (z : PowerSeries K) : j z ∈ V := ho z
  obtain ⟨hc,hm⟩ := series_peak Y V j hj (fun _ => rfl) y hh
  obtain ⟨p,u,hp,hu,ht,hl,he,hi⟩ :=
    peak_gauss hy hw hb V (fun c => hj (PowerSeries.C c)) _ (ICv.go j hg) hc hm
  have hqU := (hq _).mpr (ICv.go A.subtype hu)
  have hui : IsIntMat V u := lower_mem hl hi
  have hgeo : ICv.mp A.subtype u ∈ geoK Q A O :=
    ⟨hqU,fun i j => (u.val i j).property,hui⟩
  refine ⟨_,(hq _).mpr (ICv.go A.subtype hp),_,hgeo,?_,?_,?_⟩
  · intro i l h
    change A.subtype (p.val i l) = 0
    rw [ht i l h,map_zero]
  · intro i l h
    change A.subtype (u.val i l) = _
    rw [hl i l h]
    by_cases e : i = l <;> simp [Matrix.one_apply,e]
  · have hz : ICv.mp W y = ICv.mp A.subtype (ICv.mp j y) := by
      apply Units.ext
      apply Matrix.ext
      exact fun _ _ => rfl
    rw [hz,he,map_mul]

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY LiuWeyl.WN LiuWeyl.WG LiuWeyl.WC

variable {K E : Type} [Field K] [Field E] {n : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}
  {Q : Subgroup (M E n)ˣ}

theorem fixed_iwasawa [IsAlgClosed K]
    (O : ValuationSubring E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (solve : ConstantSolver σ f) (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    (hv : ∀ i, v (σ i) = v i)
    (hy : ∀ x, x ∈ Y ↔ ICv.good S x) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hs : ∀ x ∈ Y, ∃ y ∈ Y, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hp : ∀ p q, vanish (parabolic Y v) (p*q) →
      vanish (parabolic Y v) p ∨ vanish (parabolic Y v) q)
    (hco : co (mats Y) v) (hbr : Bruhat (mats Y) v)
    {x u k : (M E n)ˣ} (he : x = u*k) (hu : High v 0 u.val)
    (hqU : u ∈ Q) (hk : k ∈ geoK Q (Subfield.closure (Set.range W)) O)
    (hf : twistMap σ θ x = x) :
    ∃ a ∈ Q, ∃ r ∈ geoK Q (Subfield.closure (Set.range W)) O,
      x = a*r ∧ High v 0 a.val ∧ twistMap σ θ r = r := by
  have ho := series_integral O W hO
  obtain ⟨b,hb,hbf,y,hyg,ey,hht⟩ := fixed_remainder_of_solver O W hi hO v σ θ f solve
    hw hv hy hs hp he hu hf ((hq _).mp hk.1) hk.2.1 hk.2.1.inv hk.2.2
  obtain ⟨p,hpq,z,hz,ht,hl,hg⟩ := series_peak_gauss O W ho hy hq hco hbr y hyg hht
  exact iwa_join σ θ hv he hu hqU hf (series_constant_geo W ho hy hq hb)
    (series_constant_fixed W σ θ f hw hbf) hpq hz ht hl (ey.symm.trans hg)

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WY
variable {K E : Type} [Field K] [Field E] {n r : ℕ}
  {Q : Subgroup (M E n)ˣ} {w : Fin n → Lattice r} {h : Lattice r}

lemma remove_lead {u d : (M E n)ˣ} {v : Fin n → ℤ}
    (hu : SatakeLeading.upper v u.val) (hd : d.val = SatakeLeading.lead u.val) :
    Tri v (fun _ => 1) (u*d⁻¹).val := by
  have hn (j : Fin n) : u.val j j ≠ 0 := by
    have e := congrArg (fun a : M E n => a j j) d.val_inv
    change (d.val*d.inv) j j = (1 : M E n) j j at e
    rw [hd,SatakeLeading.lead,Matrix.diagonal_mul,Matrix.one_apply_eq] at e
    exact left_ne_zero_of_mul_eq_one e
  have he : (u*d⁻¹).val * d.val = u.val := by rw [←Units.val_mul,inv_mul_cancel_right]
  rw [hd,SatakeLeading.lead] at he
  intro i j hij
  apply mul_right_cancel₀ (hn j)
  have e := congrArg (fun a : M E n => a i j) he
  change ((u*d⁻¹).val * Matrix.diagonal (fun l => u.val l l)) i j = u.val i j at e
  rw [Matrix.mul_diagonal] at e
  rw [e]
  by_cases hi : i = j
  · subst j
    rw [ite_eq_left rfl,one_mul]
  rw [hu _ _ hi hij,ite_eq_right hi,zero_mul]

lemma shape_of_lead (O : ValuationSubring E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z))
    {t : Eˣ} (ht : t.val ∈ Subfield.closure (Set.range W)) (htfix : θ t.val = t.val)
    (h1 : W PowerSeries.X / t.val ∈ O) (h2 : t.val / W PowerSeries.X ∈ O)
    (hdiag : ∀ e, diagUnit w e t ∈ Q)
    {x u d k : (M E n)ˣ} (he : x = u*k)
    (hk : k ∈ geoK Q (Subfield.closure (Set.range W)) O) (hfk : twistMap σ θ k = k)
    (hu : SatakeLeading.upper (grade w h) u.val)
    (hd : d.val = SatakeLeading.lead u.val) (hfd : twistMap σ θ d = d) (hdq : d ∈ Q)
    (hax : ∃ a : (M (Subfield.closure (Set.range W)) n)ˣ,
      ICv.mp (Subfield.closure (Set.range W)).subtype a = d ∧ ∃ z, a.val = tor w z) :
    ∃ e : Lattice r, ∃ l ∈ geoK Q (Subfield.closure (Set.range W)) O,
      twistMap σ θ l = l ∧ Tri (grade w h) (fun i => t.val ^ grade w e i) (x*l⁻¹).val := by
  obtain ⟨a,ha,z,hz⟩ := hax
  obtain ⟨e,hes,hord⟩ := torus_order_map O W hi hO t.ne_zero h1 h2 w z a hz σ θ
    (fun b hb ho => (series_action_mem O W hO θ f hw b hb ho).2) (by rw [ha,hfd])
  have hov : Over (Subfield.closure (Set.range W)) d := by
    rw [←ha]
    exact fun i j => (a.val i j).property
  have hdg : WY.diag d.val := by rw [←ha]; exact (over_torus w z hz).1
  have hq := quotient_geoK (O:=O) ht hdq hov hdg (hdiag e) (by rw [←ha];exact hord)
  have heσ : grade w e = grade w e ∘ σ.symm := by
    funext i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hes (σ.symm i)
  have hdf := twist_diag σ θ htfix heσ
  refine ⟨e,(diagUnit w e t)⁻¹*d*k,(geoK _ _ _).mul_mem hq hk,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,hdf,hfd,hfk]
  · have htri : Tri (grade w h) (fun i => t.val ^ grade w e i) (diagUnit w e t).val := by
      intro i j _
      rw [diag_val,Matrix.diagonal_apply]
    have hh := (remove_lead hu hd).mul htri
    rw [he,mul_inv_rev,mul_inv_rev,inv_inv,←mul_assoc,mul_inv_cancel_right,←mul_assoc,
      Units.val_mul (u*d⁻¹)]
    simpa only [one_mul] using hh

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
    {h : Lattice r} [IsAlgClosed B] [IsAlgClosed K]

theorem rational_iwasawa (α : K →+* B) (j : B →+* E) (W : PowerSeries K →+* E)
    (hi : Function.Injective W)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hG : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ : Equiv.Perm (Fin n)) (θ : E →+* E) (f : K →+* K)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map f z)) (hv : StableDegree w σ h)
    {t : Eˣ} (ht : t.val ∈ Subfield.closure (Set.range W)) (htf : θ t.val = t.val)
    (h1 : W PowerSeries.X / t.val ∈ O) (h2 : t.val / W PowerSeries.X ∈ O)
    (solve : ConstantSolver σ f)
    (hp : ∀ m l, vanish (parabolic Y (grade w h)) (m*l) →
      vanish (parabolic Y (grade w h)) m ∨ vanish (parabolic Y (grade w h)) l)
    {x : (M E n)ˣ} (hx : x ∈ Q) (hx' : Over (Subfield.closure (Set.range W)) x)
    (hf : twistMap σ θ x = x) :
    ∃ e : Lattice r, ∃ l ∈ geoK Q (Subfield.closure (Set.range W)) O,
      twistMap σ θ l = l ∧ Tri (grade w h) (fun i => t.val ^ grade w e i) (x*l⁻¹).val := by
  let c := W.comp PowerSeries.C
  let A := Subfield.closure (Set.range W)
  have ca : ∀ z, c z ∈ A := fun _ => series_subfield W _
  have co' : ∀ z, c z ∈ O := fun _ => series_integral O W hO _
  have hco := co_pull α hg hy hG h
  have hbr := bruhat_pull α hg hy hG h
  obtain ⟨p,hp',b,hb,hu,he⟩ := field_upper c ca co' hy hq hco hbr hx hx'
  obtain ⟨u,hu',k,hk,hxk,hu'',hf'⟩ := fixed_iwasawa O W hi hO (grade w h) σ θ f
    solve hw hv hy hq (descend_stable α hg hy σ hs) hp hco hbr he hu hp' hb hf
  have eu : u = x*k⁻¹ := by rw [hxk,mul_inv_cancel_right]
  have hau : Over A u := by rw [eu];exact hx'.mul hk.2.1.inv
  have hfu : twistMap σ θ u = u := by rw [eu,map_mul,map_inv,hf,hf']
  obtain ⟨hup,d,hdq,hd,hfd,hax⟩ := rational_lead α j (c.codRestrict A ca)
    hg hq hG hr σ θ hu' hau hfu hu''
  exact shape_of_lead O W hi hO σ θ f hw ht htf h1 h2
    (fun e => (hq _).mpr (hG.diagUnit_good S hg j e t)) hxk hk hf' hup hd hfd hdq hax

end SatakeData.Cartan
end

noncomputable section
namespace SatakeData.Cartan
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} {Y : Subgroup (M K n)ˣ}
    {D : Finset (Lattice r × Lattice r)}

section
variable {J : Type} [Group J] (R : Subgroup J) (F : J →* J)

def IsRationalDbl (x t : J) :=
  ∃ a ∈ R, ∃ b ∈ R, F a = a ∧ F b = b ∧ x = a * t * b

theorem rationalize {x t : J} (hf : ∀ x ∈ R, F x ∈ R) (hx : F x = x) (ht : F t = t)
    (hd : Dbl R x t)
    (solve : ∀ d ∈ R, t⁻¹*d*t ∈ R → ∃ a ∈ R, t⁻¹*a*t ∈ R ∧ F a = a*d) :
    IsRationalDbl R F x t := by
  obtain ⟨l,hl,u,hu,he⟩ := hd
  let d := l⁻¹ * F l
  have hd : d ∈ R := R.mul_mem (R.inv_mem hl) (hf _ hl)
  have hm : F l * t * F u = l * t * u := by
    rw [he,map_mul,map_mul,ht] at hx
    exact hx
  have he' : t⁻¹*d*t = u * (F u)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    change t⁻¹ * (l⁻¹ * F l) * t * F u = u
    rw [mul_assoc _ t,mul_assoc,mul_assoc,←mul_assoc (F l),hm,mul_assoc l t u,inv_mul_cancel_left,inv_mul_cancel_left]
  obtain ⟨a,ha,ha',ea⟩ := solve d hd
    (by rw [he'];exact R.mul_mem hu (R.inv_mem (hf _ hu)))
  let p := l*a⁻¹
  let q := (t⁻¹*a*t)*u
  have hp : F p = p := by
    dsimp only [p]
    rw [map_mul,map_inv,ea,mul_inv_rev,←mul_assoc]
    have e : F l * d⁻¹ = l := by
      unfold d
      rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
    rw [e]
  have eq : x = p*t*q := by
    dsimp only [p,q]
    rw [he]
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
  refine ⟨p,R.mul_mem hl (R.inv_mem ha),q,R.mul_mem ha' hu,hp,?_,eq⟩
  rw [eq,map_mul,map_mul,ht,hp] at hx
  exact mul_left_cancel hx
end

end SatakeData.Cartan
end
