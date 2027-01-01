import Conjectures.LanglandsBridges.BridgeSatakeInverseOrbitCount
import Conjectures.LanglandsBridges.BridgeV1WeylSatakeInvariantAlgebra
import Conjectures.LanglandsBridges.V2OrbitHeckeStabilizer

-- Defs
noncomputable section

namespace AdjointSatake
open scoped Classical
variable {G D : Type} [Group G]

abbrev Left (K : Subgroup G) := G ⧸ K
abbrev Orbit (Γ K : Subgroup G) := DoubleCoset.Quotient (Γ : Set G) (K : Set G)
def cl (Γ K : Subgroup G) (y : Left K) : Orbit Γ K := DoubleCoset.mk Γ K y.out
def pick (Γ K : Subgroup G) (z : Orbit Γ K) : Left K := QuotientGroup.mk z.out
def mass (Γ K : Subgroup G) (z : Orbit Γ K) :=
  Nat.card {a : Γ // z.out⁻¹ * a.val * z.out ∈ K}
def ker (K : Subgroup G) (a : D → G) (h : D →₀ ℂ) (x y : Left K) :=
  ∑ d ∈ h.support, if x.out⁻¹ * y.out ∈ DoubleCoset.doubleCoset (a d) K K then h d else 0
def op (Γ K : Subgroup G) (J : Left K → Left K → ℂ) (f : Orbit Γ K → ℂ) (z : Orbit Γ K) :=
  ∑ᶠ y : Left K, J (pick Γ K z) y * f (cl Γ K y)
def pair (Γ K : Subgroup G) (f b : Orbit Γ K → ℂ) :=
  ∑ᶠ z, b z * f z / (mass Γ K z : ℂ)

end AdjointSatake

-- Geometry
namespace AdjointSatake
open scoped Classical
variable {G D : Type} [Group G]

theorem clMk (Γ K : Subgroup G) (x : G) :
    cl Γ K (↑x : Left K) = DoubleCoset.mk Γ K x := by
  let y : Left K := ↑x
  have he : (↑y.out : Left K) = ↑x := QuotientGroup.out_eq' y
  exact DoubleCoset.eq.mpr ⟨1, Γ.one_mem, y.out⁻¹*x, QuotientGroup.eq.mp he, by dsimp only [y]; group⟩

theorem sectionCl (Γ K : Subgroup G) (x : Orbit Γ K) : cl Γ K (pick Γ K x) = x :=
  (clMk Γ K x.out).trans (DoubleCoset.out_eq' x)

theorem orbitCl (Γ K : Subgroup G) (x y : Left K) :
    cl Γ K x = cl Γ K y ↔ ∃ g : Γ, g • x = y := by
  have e (g : Γ) : g • x = y ↔ (g.val*x.out)⁻¹*y.out ∈ K := by
    have u : (↑(g.val*x.out) : Left K) = g • x := by
      change g • (↑x.out : Left K) = g • x
      rw [QuotientGroup.out_eq']
    rw [← QuotientGroup.eq, u, QuotientGroup.out_eq']
  constructor
  · intro he
    obtain ⟨g, hg, k, hk, eq⟩ := DoubleCoset.eq.mp he
    refine ⟨⟨g, hg⟩, (e _).mpr ?_⟩
    change (g*x.out)⁻¹*y.out ∈ K
    rw [eq, inv_mul_cancel_left]
    exact hk
  · rintro ⟨g, hg⟩
    exact DoubleCoset.eq.mpr ⟨g.val, g.property, (g.val*x.out)⁻¹*y.out,
      (e _).mp hg, by group⟩

private theorem transport (K : Subgroup G) (a : G) {x y u v : G}
    (hx : (↑x : Left K) = ↑u) (hy : (↑y : Left K) = ↑v) :
    x⁻¹*y ∈ DoubleCoset.doubleCoset a K K ↔ u⁻¹*v ∈ DoubleCoset.doubleCoset a K K := by
  have he : DoubleCoset.mk K K (x⁻¹*y) = DoubleCoset.mk K K (u⁻¹*v) :=
    DoubleCoset.eq.mpr ⟨u⁻¹*x, QuotientGroup.eq.mp hx.symm, y⁻¹*v,
      QuotientGroup.eq.mp hy, by group⟩
  have m (b : G) : b ∈ DoubleCoset.doubleCoset a K K ↔
      DoubleCoset.mk K K a = DoubleCoset.mk K K b :=
    DoubleCoset.mem_doubleCoset.trans DoubleCoset.eq.symm
  rw [m, m, he]

private theorem kerMk (K : Subgroup G) (a : D → G) (h : D →₀ ℂ) (x y : G) :
    ker K a h (↑x : Left K) (↑y : Left K) =
      ∑ d ∈ h.support, if x⁻¹*y ∈ DoubleCoset.doubleCoset (a d) K K then h d else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  rw [transport K (a d) (QuotientGroup.out_eq' (↑x : Left K))
    (QuotientGroup.out_eq' (↑y : Left K))]

theorem invariantKernel (K : Subgroup G) (a : D → G) (h : D →₀ ℂ)
    (g : G) (x y : Left K) : ker K a h (g • x) (g • y) = ker K a h x y := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  change ker K a h (↑(g*x) : Left K) (↑(g*y) : Left K) =
    ker K a h (↑x : Left K) (↑y : Left K)
  rw [kerMk, kerMk, show (g*x)⁻¹*(g*y) = x⁻¹*y by group]

private theorem invDC (K : Subgroup G) {a z : G}
    (hz : z ∈ DoubleCoset.doubleCoset a K K) :
    z⁻¹ ∈ DoubleCoset.doubleCoset a⁻¹ K K := by
  obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
  exact DoubleCoset.mem_doubleCoset.mpr ⟨v⁻¹, K.inv_mem hv, u⁻¹, K.inv_mem hu, by group⟩

theorem symmetricKernel (K : Subgroup G) (a : D → G) (h : D →₀ ℂ)
    (rev : D → D) (hr : Function.Involutive rev)
    (he : ∀ d, DoubleCoset.doubleCoset (a (rev d)) K K = DoubleCoset.doubleCoset (a d)⁻¹ K K)
    (hh : ∀ d, h (rev d) = h d) (x y : Left K) : ker K a h x y = ker K a h y x := by
  have hm (d : D) : rev d ∈ h.support ↔ d ∈ h.support := by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hh]
  unfold ker
  apply Finset.sum_bij (fun d _ => rev d)
  · exact fun d hd => (hm d).mpr hd
  · exact fun _ _ _ _ e => hr.injective e
  · exact fun d hd => ⟨rev d, (hm d).mpr hd, hr d⟩
  · intro d _
    have ht : y.out⁻¹*x.out ∈ DoubleCoset.doubleCoset (a d)⁻¹ K K ↔
        x.out⁻¹*y.out ∈ DoubleCoset.doubleCoset (a d) K K := by
      constructor <;> intro hz <;> simpa only [mul_inv_rev, inv_inv] using invDC K hz
    rw [he, hh, ht]

theorem row (K B : Subgroup G) (a : D → G) (h : D →₀ ℂ)
    (n : D → ℕ) (p : ∀ d, Fin (n d) → B)
    (hp : ∀ d, (∀ g, g ∈ DoubleCoset.doubleCoset (a d) K K ↔ ∃ j, (p d j).val⁻¹ * g ∈ K) ∧
      ∀ j k, (p d j).val⁻¹ * (p d k).val ∈ K → j = k) (g : G) :
    (Function.support (ker K a h (↑g : Left K))).Finite ∧
      ∀ f : Left K → ℂ, (∑ᶠ y, ker K a h (↑g : Left K) y * f y) =
        ∑ d ∈ h.support, h d * ∑ i, f (↑(g * (p d i).val) : Left K) := by
  let u (d : D) (i : Fin (n d)) : Left K := ↑(g * (p d i).val)
  let S (d : D) := Finset.univ.image (u d)
  let R := h.support.biUnion S
  have inj (d : D) : Function.Injective (u d) := by
    intro i j he
    have hh : (g*(p d i).val)⁻¹ * (g*(p d j).val) ∈ K := QuotientGroup.eq.mp he
    apply (hp d).2
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hh
  have rep (y : Left K) :
      ker K a h (↑g : Left K) y = ∑ d ∈ h.support, if y ∈ S d then h d else 0 := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    change ker K a h (↑g : Left K) (↑y : Left K) =
      ∑ d ∈ h.support, if (↑y : Left K) ∈ S d then h d else 0
    rw [kerMk]
    apply Finset.sum_congr rfl
    intro d _
    have e : (↑y : Left K) ∈ S d ↔ g⁻¹*y ∈ DoubleCoset.doubleCoset (a d) K K := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, u, QuotientGroup.eq,
        mul_inv_rev, mul_assoc, (hp d).1]
    by_cases hy : (↑y : Left K) ∈ S d
    · rw [ite_eq_left (e.mp hy), ite_eq_left hy]
    · rw [ite_eq_right (mt e.mpr hy), ite_eq_right hy]
  have supp : Function.support (ker K a h (↑g : Left K)) ⊆ (R : Set (Left K)) := by
    intro y hy
    by_contra he
    apply hy
    rw [rep]
    apply Finset.sum_eq_zero
    intro d hd
    exact ite_eq_right (fun hm => he (Finset.mem_biUnion.mpr ⟨d, hd, hm⟩))
  refine ⟨R.finite_toSet.subset supp, ?_⟩
  intro f
  have hs : Function.support (fun y => ker K a h (↑g : Left K) y * f y) ⊆ (R : Set (Left K)) :=
    fun _ hy => supp (left_ne_zero_of_mul hy)
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp_rw [rep, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have sf : R.filter (fun y => y ∈ S d) = S d := by
    ext y
    exact ⟨fun e => (Finset.mem_filter.mp e).2,
      fun e => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, hd, e⟩, e⟩⟩
  rw [← Finset.sum_filter, sf, Finset.mul_sum]
  exact Finset.sum_image (f := fun y => h d * f y) (inj d).injOn

theorem operatorFormula (Γ K B : Subgroup G) (a : D → G) (h : D →₀ ℂ)
    (n : D → ℕ) (p : ∀ d, Fin (n d) → B)
    (hp : ∀ d, (∀ g, g ∈ DoubleCoset.doubleCoset (a d) K K ↔ ∃ j, (p d j).val⁻¹ * g ∈ K) ∧
      ∀ j k, (p d j).val⁻¹ * (p d k).val ∈ K → j = k)
    (f : Orbit Γ K → ℂ) (g : G) :
    op Γ K (ker K a h) f (DoubleCoset.mk Γ K g) =
      ∑ d ∈ h.support, h d * ∑ i, f (DoubleCoset.mk Γ K (g * (p d i).val)) := by
  let z := DoubleCoset.mk Γ K g
  obtain ⟨γ, hγ⟩ := (orbitCl Γ K (pick Γ K z) (↑g : Left K)).mp
    ((sectionCl Γ K z).trans (clMk Γ K g).symm)
  have qγ (y : Left K) : cl Γ K (γ • y) = cl Γ K y :=
    ((orbitCl Γ K y (γ • y)).mpr ⟨γ, rfl⟩).symm
  calc
    _ = ∑ᶠ y : Left K, ker K a h (↑g : Left K) y * f (cl Γ K y) := by
      rw [← finsum_comp_equiv (MulAction.toPerm γ)
        (f := fun y : Left K => ker K a h (↑g : Left K) y * f (cl Γ K y))]
      apply finsum_congr
      intro y
      change ker K a h (pick Γ K z) y * f (cl Γ K y) =
        ker K a h (↑g : Left K) (γ • y) * f (cl Γ K (γ • y))
      rw [← hγ, qγ]
      exact congrArg (fun z => z * f (cl Γ K y)) (invariantKernel K a h γ.val _ _).symm
    _ = _ := by
      simpa only [clMk] using (row K B a h n p hp g).2 (fun y => f (cl Γ K y))

end AdjointSatake

-- Algebra
noncomputable section
namespace AdjointSatake
open scoped Classical
abbrev Lat (s : ℕ) := Multiplicative (Fin s → ℤ)
abbrev RingL (s : ℕ) := MonoidAlgebra ℂ (Lat s)
abbrev Tor (s : ℕ) := Lat s →* ℂˣ

variable {s : ℕ} {D : Type}
def evalL (t : Tor s) := MonoidAlgebra.lift ℂ ℂ (Lat s) ((Units.coeHom ℂ).comp t)
def expand (P : D → RingL s) (h : D →₀ ℂ) := ∑ d ∈ h.support, h d • P d

private def point (j : Fin s) : Tor s where
  toFun x := Units.mk0 ((↑((2 : ℝ) ^ (x.toAdd j)) : ℂ))
    (Complex.ofReal_ne_zero.mpr (zpow_ne_zero _ (by norm_num)))
  map_one' := by
    apply Units.ext
    change (↑((2 : ℝ) ^ (0 : ℤ)) : ℂ) = 1
    simp
  map_mul' x y := by
    apply Units.ext
    change (↑((2 : ℝ) ^ (x.toAdd j + y.toAdd j)) : ℂ) =
      (↑((2 : ℝ) ^ (x.toAdd j)) : ℂ) * (↑((2 : ℝ) ^ (y.toAdd j)) : ℂ)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Complex.ofReal_mul]

private def character (x : Lat s) : Tor s →* ℂ where
  toFun t := (t x).val
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem sep {a b : RingL s} (h : ∀ t, evalL t a = evalL t b) : a = b := by
  have inj : Function.Injective (character (s := s)) := by
    intro x y e
    apply Multiplicative.toAdd.injective
    funext j
    have hj := DFunLike.congr_fun e (point j)
    change (↑((2 : ℝ) ^ (x.toAdd j)) : ℂ) = (↑((2 : ℝ) ^ (y.toAdd j)) : ℂ) at hj
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (Complex.ofReal_injective hj)
  have li : LinearIndependent ℂ (fun x : Lat s => ⇑(character x)) :=
    (linearIndependent_monoidHom (Tor s) ℂ).comp character inj
  apply MonoidAlgebra.coeff_injective
  apply li
  funext t
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  have e := h t
  rw [evalL, MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply] at e
  exact e

private theorem evMap (t : Tor s) (w : MulAut (Lat s)) (a : RingL s) :
    evalL t (MonoidAlgebra.mapDomainAlgHom ℂ ℂ w.toMonoidHom a) =
      evalL (t.comp w.toMonoidHom) a := by
  rw [← MonoidAlgebra.sum_coeff_single a]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  change evalL t (MonoidAlgebra.mapDomain w.toMonoidHom
    (MonoidAlgebra.single x (a.coeff x))) = _
  rw [MonoidAlgebra.mapDomain_single]
  simp only [evalL, MonoidAlgebra.lift_single]
  rfl

private theorem injExpand (P : D → RingL s) (ht : Lat s → ℕ) (lead : D → Lat s)
    (hl : ∀ d, (P d).coeff (lead d) ≠ 0)
    (htl : ∀ d e, ht (lead e) ≤ ht (lead d) → e ≠ d → (P e).coeff (lead d) = 0) :
    Function.Injective (expand P) := by
  change Function.Injective (Finsupp.linearCombination ℂ P)
  apply linearIndependent_iff.mpr
  intro h he
  by_contra hn
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image h.support (fun e => ht (lead e))
    (Finsupp.support_nonempty_iff.mpr hn)
  let co : RingL s →+ ℂ :=
    { toFun := fun f => f.coeff (lead d), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have e := congrArg co he
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at e
  change ∑ i ∈ h.support, h i * (P i).coeff (lead d) = 0 at e
  rw [Finset.sum_eq_single_of_mem d hd
    (fun i hi ne => by rw [htl d i (hmax i hi) ne, mul_zero])] at e
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hd) (hl d) e

private theorem chareq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (h : ∃ T : (Matrix (Fin m) (Fin m) ℂ)ˣ, B = T.val * A * (T⁻¹).val) :
    B.charpoly = A.charpoly := by
  obtain ⟨T, rfl⟩ := h
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem algebraStep {W : Type} [Group W] [Fintype W]
    (σ : W →* MulAut (Lat s)) (P : D → RingL s) (ht : Lat s → ℕ) (lead : D → Lat s)
    (rev : D → D) (hr : Function.Involutive rev)
    (hp : ∀ (t : Tor s) d, evalL t (P (rev d)) = evalL t⁻¹ (P d))
    (htw : ∀ w x, ht (σ w x) = ht x)
    (hinv : ∀ d w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P d) = P d)
    (hspan : ∀ x, ∃ d, (P d).coeff x ≠ 0 ∧ ∀ y, (P d).coeff y ≠ 0 →
      ht y < ht x ∨ ∃ w, y = σ w x)
    (hl : ∀ d, (P d).coeff (lead d) ≠ 0)
    (htl : ∀ d e, ht (lead e) ≤ ht (lead d) → e ≠ d → (P e).coeff (lead d) = 0)
    (m : ℕ) (M : Matrix (Fin m) (Fin m) (RingL s)) :
    let mat := fun t => M.map (evalL t)
    let similar := fun A B : Matrix (Fin m) (Fin m) ℂ =>
      ∃ T : (Matrix (Fin m) (Fin m) ℂ)ˣ, B = T.val * A * (T⁻¹).val
    (∀ t w, similar (mat t) (mat (t.comp (σ w).toMonoidHom))) →
    (∀ t, similar (mat t) (mat t⁻¹)) →
    Function.Injective (expand P) ∧ ∀ j : ℕ, ∃ h : D →₀ ℂ,
      expand P h = M.charpoly.coeff j ∧
      (∀ t, evalL t (expand P h) = (mat t).charpoly.coeff j) ∧
      (∀ d, h (rev d) = h d) := by
  intro mat similar hweyl hrev
  have hinj := injExpand P ht lead hl htl
  refine ⟨hinj, ?_⟩
  intro j
  have hcoeff (t : Tor s) : evalL t (M.charpoly.coeff j) = (mat t).charpoly.coeff j := by
    change (evalL t).toRingHom (M.charpoly.coeff j) =
      (M.map (evalL t).toRingHom).charpoly.coeff j
    rw [Matrix.charpoly_map, Polynomial.coeff_map]
  have inv : ∀ w : W, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom
      (M.charpoly.coeff j) = M.charpoly.coeff j := by
    intro w
    apply sep
    intro t
    rw [evMap, hcoeff, hcoeff, chareq (hweyl t w)]
  have mem := (span261 σ P ht htw hinv hspan (M.charpoly.coeff j)).mp inv
  rw [← Finsupp.range_linearCombination] at mem
  obtain ⟨h, he⟩ := mem
  change expand P h = M.charpoly.coeff j at he
  refine ⟨h, he, fun t => by rw [he, hcoeff], ?_⟩
  let e : Equiv.Perm D := ⟨rev, rev, hr, hr⟩
  have es : h.equivMapDomain e = h := by
    apply hinj
    apply sep
    intro t
    calc
      evalL t (expand P (h.equivMapDomain e)) = evalL t⁻¹ (expand P h) := by
        change evalL t (∑ d ∈ h.support.map e.toEmbedding, h (e.symm d) • P d) = _
        rw [Finset.sum_map]
        simp only [expand, map_sum, map_smul, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        simp only [show ∀ d, e d = rev d from fun _ => rfl, hp]
      _ = _ := by rw [he, hcoeff, hcoeff, chareq (hrev t)]
  intro d
  exact DFunLike.congr_fun es d

end AdjointSatake

namespace AdjointSatake
open scoped Classical

theorem inverseP {G D : Type} [Group G] {s : ℕ} (K B : Subgroup G) (a : D → G)
    (rev : D → D) (n : D → ℕ) (p : ∀ d, Fin (n d) → B)
    (heightMap : B →* Lat s) (δ : B →* ℂˣ) :
    let U := K.subgroupOf B
    let count := fun b : B => Set.range (fun u : U => (↑(u.val * b) : B ⧸ U))
    let P := fun d => ∑ j, MonoidAlgebra.single (heightMap (p d j)) (δ (p d j) : ℂ)
    (∀ d, DoubleCoset.doubleCoset (a (rev d)) K K = DoubleCoset.doubleCoset (a d)⁻¹ K K) →
    (∀ d, (∀ g, g ∈ DoubleCoset.doubleCoset (a d) K K ↔ ∃ j, (p d j).val⁻¹ * g ∈ K) ∧
      ∀ j k, (p d j).val⁻¹ * (p d k).val ∈ K → j = k) →
    (∀ u ∈ U, δ u = 1 ∧ heightMap u = 1) →
    (∀ b : B, (count b).Finite ∧ (Nat.card (count b) : ℂ) * (δ b).val ^ 2 =
      (Nat.card (count b⁻¹) : ℂ)) →
    ∀ (t : Tor s) d, evalL t (P (rev d)) = evalL t⁻¹ (P d) := by
  intro U count P he hp hu hc t d
  let χ := t.comp heightMap
  have hχ (u : B) (h : u ∈ U) : δ u = 1 ∧ χ u = 1 := by
    refine ⟨(hu u h).1, ?_⟩
    rw [show χ u = t (heightMap u) from rfl, (hu u h).2, map_one]
  have hr := hp (rev d)
  rw [he d] at hr
  have h := Conjectures.LanglandsBridges.BridgeSatakeInverseOrbitCount G K B δ χ hχ hc
    (a d) (n d) (n (rev d)) (p d) (p (rev d)) (hp d) hr
  simpa only [P, evalL, map_sum, MonoidAlgebra.lift_single, MonoidHom.comp_apply,
    Units.coeHom_apply, smul_eq_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, χ] using h

end AdjointSatake

-- Pair
namespace AdjointSatake
open scoped Classical
variable {G : Type} [Group G] {Γ K : Subgroup G}

private theorem pairCombine (u v w : Orbit Γ K → ℂ)
    (hu : (Function.support u).Finite) (hv : (Function.support v).Finite)
    (c : ℂ) (he : ∀ z, w z = u z + c * v z) :
    (Function.support w).Finite ∧
      ∀ f, pair Γ K f w = pair Γ K f u + c * pair Γ K f v := by
  let S := (hu.union hv).toFinset
  have su : Function.support u ⊆ (S : Set (Orbit Γ K)) := fun _ hz =>
    (hu.union hv).mem_toFinset.mpr (Or.inl hz)
  have sv : Function.support v ⊆ (S : Set (Orbit Γ K)) := fun _ hz =>
    (hu.union hv).mem_toFinset.mpr (Or.inr hz)
  have sw : Function.support w ⊆ (S : Set (Orbit Γ K)) := by
    intro z hz
    by_contra h
    have eu : u z = 0 := by by_contra hne; exact h (su hne)
    have ev : v z = 0 := by by_contra hne; exact h (sv hne)
    apply hz
    rw [he, eu, ev, mul_zero, add_zero]
  refine ⟨S.finite_toSet.subset sw, ?_⟩
  intro f
  have val (b : Orbit Γ K → ℂ) (hb : Function.support b ⊆ (S : Set (Orbit Γ K))) :
      pair Γ K f b = ∑ z ∈ S, b z * f z / (mass Γ K z : ℂ) := by
    apply finsum_eq_sum_of_support_subset
    intro z hz
    apply hb
    intro h
    apply hz
    simp [h]
  rw [val w sw, val u su, val v sv, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [he]
  ring

theorem pairing {G : Type} [Group G] (Γ K : Subgroup G) (J : Left K → Left K → ℂ)
    (hfin : ∀ z : Orbit Γ K, Finite {a : Γ // z.out⁻¹ * a.val * z.out ∈ K})
    (hzero : ∀ x, (Function.support (J x)).Finite)
    (hsymm : ∀ x y, J x y = J y x)
    (hinv : ∀ (g : G) x y, J (g • x) (g • y) = J x y)
    (hr : ∀ x, cl Γ K (pick Γ K x) = x)
    (hq : ∀ x y : Left K, cl Γ K x = cl Γ K y ↔ ∃ g : Γ, g • x = y) :
    (∀ b, (Function.support b).Finite → (Function.support (op Γ K J b)).Finite) ∧
    (∀ f b, (Function.support b).Finite → pair Γ K f (op Γ K J b) = pair Γ K (op Γ K J f) b) ∧
    ∀ f c, (∀ b, (Function.support b).Finite → pair Γ K f (op Γ K J b) = c * pair Γ K f b) →
      op Γ K J f = c • f := by
  let d := fun x y : Orbit Γ K => if y = x then (1 : ℂ) else 0
  have du (x : Orbit Γ K) : Function.support (d x) ⊆ (↑({x} : Finset (Orbit Γ K)) : Set (Orbit Γ K)) := by
    intro y hy
    by_contra h
    have hne : y ≠ x := by simpa using h
    exact hy (ite_eq_right hne)
  have df (x : Orbit Γ K) : (Function.support (d x)).Finite :=
    ({x} : Finset (Orbit Γ K)).finite_toSet.subset (du x)
  have pd (f : Orbit Γ K → ℂ) (x : Orbit Γ K) :
      pair Γ K f (d x) = f x / (mass Γ K x : ℂ) := by
    have hs : Function.support (fun z => d x z * f z / (mass Γ K z : ℂ)) ⊆
        (↑({x} : Finset (Orbit Γ K)) : Set (Orbit Γ K)) := by
      intro z hz
      apply du x
      intro h
      apply hz
      simp [h]
    rw [pair, finsum_eq_sum_of_support_subset _ hs, Finset.sum_singleton]
    simp [d]
  let e (x : Orbit Γ K) : MulAction.stabilizer Γ (pick Γ K x) ≃
      {a : Γ // x.out⁻¹ * a.val * x.out ∈ K} :=
    Equiv.subtypeEquivRight fun a => by
      change (↑(a.val * x.out) : Left K) = ↑x.out ↔ x.out⁻¹ * a.val * x.out ∈ K
      rw [eq_comm, QuotientGroup.eq, mul_assoc]
  have hf (x : Orbit Γ K) : Finite (MulAction.stabilizer Γ (pick Γ K x)) :=
    by
      have := hfin x
      exact Finite.of_equiv _ (e x).symm
  have hm (x : Orbit Γ K) : Nat.card (MulAction.stabilizer Γ (pick Γ K x)) = mass Γ K x :=
    Nat.card_congr (e x)
  have hmne (x : Orbit Γ K) : (mass Γ K x : ℂ) ≠ 0 := by
    have := hf x
    rw [← hm]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have trans : (fun x y => J y x) = J := funext fun x => funext fun y => hsymm y x
  have hj (x : Left K) :
      (Function.support (J x)).Finite ∧ (Function.support (fun y => J y x)).Finite := by
    have eq : (fun y => J y x) = J x := congrFun trans x
    exact ⟨hzero x, eq.symm ▸ hzero x⟩
  have pt := Conjectures.LanglandsBridges.V2OrbitHeckeStabilizer ℂ Γ (Left K) (Orbit Γ K)
    (pick Γ K) (cl Γ K) J hr hq hf hj (fun g x y => hinv g.val x y)
  have delta (x : Orbit Γ K) :
      (Function.support (op Γ K J (d x))).Finite ∧
      ∀ f, pair Γ K f (op Γ K J (d x)) = pair Γ K (op Γ K J f) (d x) := by
    refine ⟨(pt x).1, ?_⟩
    intro f
    rw [pd]
    have eq := (pt x).2 f
    change (∑ᶠ y, op Γ K J (d x) y * f y /
      (Nat.card (MulAction.stabilizer Γ (pick Γ K y)) : ℂ)) =
      op Γ K (fun a b => J b a) f x /
      (Nat.card (MulAction.stabilizer Γ (pick Γ K x)) : ℂ) at eq
    simp only [trans, hm] at eq
    exact eq
  have finiteSum (S : Finset (Orbit Γ K)) :
      ∀ b : Orbit Γ K → ℂ, Function.support b ⊆ (S : Set (Orbit Γ K)) →
        (Function.support (op Γ K J b)).Finite ∧
        ∀ f, pair Γ K f (op Γ K J b) = pair Γ K (op Γ K J f) b := by
    induction S using Finset.induction_on with
    | empty =>
      intro b hb
      have bz : b = 0 := by
        funext z
        by_contra h
        exact Finset.notMem_empty z (hb h)
      have oz : op Γ K J 0 = 0 := by funext z; simp [op]
      rw [bz, oz]
      simp [pair]
    | @insert x S hx ih =>
      intro b hb
      let b' := fun z => if z = x then (0 : ℂ) else b z
      have hs : Function.support b' ⊆ (S : Set (Orbit Γ K)) := by
        intro z hz
        by_cases he : z = x
        · exact (hz (ite_eq_left he)).elim
        · have h : b z ≠ 0 := by simpa [b', he] using (show b' z ≠ 0 from hz)
          exact (Finset.mem_insert.mp (hb h)).resolve_left he
      have eb (z) : b z = b' z + b x * d x z := by
        by_cases he : z = x <;> simp [b', d, he]
      have eo (z) : op Γ K J b z = op Γ K J b' z + b x * op Γ K J (d x) z := by
        let A := (hzero (pick Γ K z)).toFinset
        have val (a : Orbit Γ K → ℂ) : op Γ K J a z =
            ∑ y ∈ A, J (pick Γ K z) y * a (cl Γ K y) := by
          apply finsum_eq_sum_of_support_subset
          intro y hy
          exact (hzero _).mem_toFinset.mpr (left_ne_zero_of_mul hy)
        rw [val, val, val, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        rw [eb (cl Γ K y)]
        ring
      obtain ⟨hs', ep⟩ := ih b' hs
      obtain ⟨fs, eq⟩ := pairCombine _ _ _ hs' (delta x).1 (b x) eo
      refine ⟨fs, ?_⟩
      intro f
      rw [eq f, ep f, (delta x).2 f]
      exact ((pairCombine _ _ _ (S.finite_toSet.subset hs) (df x) (b x) eb).2 _).symm
  have all (b : Orbit Γ K → ℂ) (hb : (Function.support b).Finite) :=
    finiteSum hb.toFinset b (fun _ h => hb.mem_toFinset.mpr h)
  refine ⟨fun b hb => (all b hb).1, fun f b hb => (all b hb).2 f, ?_⟩
  intro f c hh
  funext x
  have he := hh (d x) (df x)
  rw [(delta x).2 f, pd, pd, ← mul_div_assoc] at he
  exact (div_left_inj₀ (hmne x)).mp he

end AdjointSatake

-- proof
open AdjointSatake

theorem Conjectures.LanglandsBridges.V3OccurAdjointSatakeKernelReconstruction : (by
  classical
  exact
    ∀ (G W D : Type) [Group G] [Group W] [Fintype W]
      (Γ K B : Subgroup G) (s : ℕ),
    let X := Multiplicative (Fin s → ℤ)
    let R := MonoidAlgebra ℂ X
    let Y := G ⧸ K
    let Z := DoubleCoset.Quotient (Γ : Set G) (K : Set G)
    let cl := fun y : Y => DoubleCoset.mk Γ K y.out
    let pick := fun z : Z => (QuotientGroup.mk z.out : Y)
    let mass := fun z : Z => Nat.card {a : Γ // z.out⁻¹ * a.val * z.out ∈ K}
    ∀ (σ : W →* MulAut X) (ht : X → ℕ) (lead : D → X) (a : D → G)
      (rev : D → D) (n : D → ℕ) (p : ∀ d, Fin (n d) → B)
      (heightMap : B →* X) (δ : B →* ℂˣ),
    let U := K.subgroupOf B
    let count := fun b : B => Set.range (fun u : U => (↑(u.val * b) : B ⧸ U))
    let P := fun d => ∑ j, MonoidAlgebra.single (heightMap (p d j)) (δ (p d j) : ℂ)
    let ev := fun t : X →* ℂˣ => MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp t)
    let sat := fun h : D →₀ ℂ => ∑ d ∈ h.support, h d • P d
    let ker := fun (h : D →₀ ℂ) (x y : Y) =>
      ∑ d ∈ h.support, if x.out⁻¹ * y.out ∈ DoubleCoset.doubleCoset (a d) K K then h d else 0
    let op := fun (h : D →₀ ℂ) (f : Z → ℂ) (z : Z) =>
      ∑ᶠ y : Y, ker h (pick z) y * f (cl y)
    let pair := fun (f b : Z → ℂ) => ∑ᶠ z, b z * f z / (mass z : ℂ)
    (∀ z : Z, Finite {a : Γ // z.out⁻¹ * a.val * z.out ∈ K}) →
    Function.Involutive rev →
    (∀ d, DoubleCoset.doubleCoset (a (rev d)) K K = DoubleCoset.doubleCoset (a d)⁻¹ K K) →
    (∀ d, (∀ g, g ∈ DoubleCoset.doubleCoset (a d) K K ↔ ∃ j, (p d j).val⁻¹ * g ∈ K) ∧
      ∀ j k, (p d j).val⁻¹ * (p d k).val ∈ K → j = k) →
    (∀ u ∈ U, δ u = 1 ∧ heightMap u = 1) →
    (∀ b : B, (count b).Finite ∧ (Nat.card (count b) : ℂ) * (δ b).val ^ 2 =
      (Nat.card (count b⁻¹) : ℂ)) →
    (∀ w m, ht (σ w m) = ht m) →
    (∀ d w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P d) = P d) →
    (∀ m, ∃ d, (P d).coeff m ≠ 0 ∧ ∀ x, (P d).coeff x ≠ 0 → ht x < ht m ∨ ∃ w, x = σ w m) →
    (∀ d, (P d).coeff (lead d) ≠ 0) →
    (∀ d e, ht (lead e) ≤ ht (lead d) → e ≠ d → (P e).coeff (lead d) = 0) →
    ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) R),
    let mat := fun t => M.map (ev t)
    let similar := fun A B : Matrix (Fin m) (Fin m) ℂ =>
      ∃ T : (Matrix (Fin m) (Fin m) ℂ)ˣ, B = T.val * A * (T⁻¹).val
    (∀ t w, similar (mat t) (mat (t.comp (σ w).toMonoidHom))) →
    (∀ t, similar (mat t) (mat t⁻¹)) →
    Function.Injective sat ∧
    ∀ j : ℕ, ∃! h : D →₀ ℂ,
      sat h = M.charpoly.coeff j ∧
      (∀ t, ev t (sat h) = (mat t).charpoly.coeff j) ∧
      (∀ d, h (rev d) = h d) ∧
      (∀ x, (Function.support (ker h x)).Finite) ∧
      (∀ x y, ker h x y = ker h y x) ∧
      (∀ (g : G) x y, ker h (g • x) (g • y) = ker h x y) ∧
      (∀ f g, op h f (DoubleCoset.mk Γ K g) =
        ∑ d ∈ h.support, h d * ∑ i, f (DoubleCoset.mk Γ K (g * (p d i).val))) ∧
      (∀ b, (Function.support b).Finite → (Function.support (op h b)).Finite) ∧
      (∀ f b, (Function.support b).Finite → pair f (op h b) = pair (op h f) b) ∧
      ∀ f c, (∀ b, (Function.support b).Finite → pair f (op h b) = c * pair f b) →
        op h f = c • f) := by
  classical
  intro G W D _ _ _ Γ K B s X R Y Z cl pick mass σ ht lead a rev n p heightMap δ
    U count P ev sat ker op pair hfin hr he hp hu hc htw hi hspan hl htl m M mat similar hw hinv
  have hP : ∀ (t : Tor s) d, evalL t (P (rev d)) = evalL t⁻¹ (P d) :=
    inverseP K B a rev n p heightMap δ he hp hu hc
  obtain ⟨hinj, hall⟩ :=
    algebraStep σ P ht lead rev hr hP htw hi hspan hl htl m M hw hinv
  refine ⟨hinj, ?_⟩
  intro j
  obtain ⟨h, heq, hspec, hrev⟩ := hall j
  have hs (x : Y) : (Function.support (ker h x)).Finite := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact (row K B a h n p hp g).1
  have hsym := symmetricKernel K a h rev hr he hrev
  have hg := invariantKernel K a h
  have hpair := pairing Γ K (ker h) hfin hs hsym hg (sectionCl Γ K) (orbitCl Γ K)
  refine ⟨h, ⟨heq, hspec, hrev, hs, hsym, hg, operatorFormula Γ K B a h n p hp, hpair⟩, ?_⟩
  intro h' hh'
  exact hinj (hh'.1.trans heq.symm)
