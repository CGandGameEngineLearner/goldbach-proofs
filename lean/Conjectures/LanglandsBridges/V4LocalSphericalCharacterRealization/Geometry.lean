import Mathlib
import Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Instability
import Conjectures.LanglandsBridges.BridgeV1WeylSatakeInvariantAlgebra
import Conjectures.LanglandsBridges.SatakeInvariantSpectrumLift

namespace InnerFlag
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData
noncomputable section
variable {E : Type} [Field E] {n : ℕ} {v : Fin n → ℤ} {g : (M E n)ˣ}
    {U : M E n} {A : M E n} {d : Fin n → E}
open LiuWeyl.WG LiuWeyl.WC SatakeLeading
variable {B : Type} [Field B] [IsAlgClosed B]
  {G : Subgroup (M B n)ˣ} {P : Subgroup (M E n)ˣ}
  {r : ℕ} {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h : Lattice r} {S : Set (MvPolynomial (Bi n) ℤ)}

set_option maxHeartbeats 3000000 in
lemma upper_base (mg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M B n)ˣ} (hx : x ∈ G) (hh : High (grade w h) 0 x.val) :
    SatakeLeading.upper (grade w h) x.val := by
  let y := WC.ray (grade w h) x.val 0
  have hy : y ∈ mats G := ray_limit (group G) mg.isClosed (mg.grade_co h) (mats_mem hx) hh
  have hyb : block (grade w h) y := by
    intro i j hn
    dsimp [y, WC.ray]
    rcases lt_or_gt_of_ne hn with he|he
    · rw [hh i j (sub_neg.mpr he),zero_mul]
    rw [zero_pow (by omega : (grade w h i - grade w h j).toNat ≠ 0),mul_zero]
  have hup : SatakeLeading.upper (grade w h) y := by
    obtain ⟨a,ha,he⟩ := hy
    rw [←he] at hyb ⊢
    obtain ⟨z,hz,hzn,ht,hm⟩ := mg.middle h hr ha
    have hb : block (grade w h) z.val := by
      apply (pt_block _ _).mpr
      intro c
      let Y := pt (grade w h) c
      have hY : lead Y = Y := by
        ext i j
        by_cases e : i=j <;> simp [lead,Y,pt,e]
      have hu (i) : Y i i ≠ 0 := by rw [show Y = pt (grade w h) c from rfl,pt,Matrix.diagonal_apply_eq]; exact (c^grade w h i).ne_zero
      have hcomm := (pt_block _ _).mp hyb c
      have eq := hm 1 Y (fun _ => rfl) hY hu (by exact hcomm)
      exact eq
    apply ht
    exact ⟨mats_mem hz,regular_central (group G) mg.irreducible mg.isClosed mg.param mg.maximal
      _ (mg.grade_co h) (mg.regular h hr) _ (torGroup_normal hz hzn) hb⟩
  intro i j ne le
  rcases le.eq_or_lt with he|he
  · have hz := hup i j ne le
    simpa [y,WC.ray,he] using hz
  exact hh i j (sub_neg.mpr he)

set_option maxHeartbeats 3000000 in
lemma upper_high (mg : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (ι : B →+* E) (hg : ∀ g, g∈G ↔ ICv.good S g)
    (hx : ICv.good S g) (hh : High (grade w h) 0 g.val) :
    SatakeLeading.upper (grade w h) g.val := by
  have hh' : High (grade w h) 0 (g.val - 1) := by
    intro i j he
    have hn : i ≠ j := fun e => (sub_neg.mp he).ne (congrArg _ e)
    rw [Matrix.sub_apply,hh _ _ he,Matrix.one_apply_ne hn,sub_zero]
  intro i j hn le
  have hz := high_relation_transfer S hg ι hx hh' i j i j 0 (by
    intro y hy ha
    rw [mul_zero]
    apply upper_base mg hr hy _ i j hn le
    intro a b e
    have hn' : a ≠ b := fun e' => (sub_neg.mp e).ne (congrArg _ e')
    simpa only [Matrix.sub_apply,Matrix.one_apply_ne hn',sub_zero] using ha a b e)
  rwa [map_zero,mul_zero] at hz

set_option maxHeartbeats 3000000 in
lemma closed_of_good (hp : ∀ x, x ∈ P ↔ ICv.good S x) : WG.closed (mats P) := by
  intro x hx hpt
  refine ⟨hx.unit,(hp _).mpr ?_,rfl⟩
  intro f hf
  let l := MvPolynomial.map (Int.castRingHom E) f
  have he (y : (M E n)ˣ) : MvPolynomial.eval (coord y.val y.inv) l = ICv.ev y f := by
    unfold l
    rw [MvPolynomial.eval_map]
    rfl
  obtain ⟨m,p,hr⟩ := rat_eval l
  have hz : WG.zero (mats P) p := by
    rintro _ ⟨y,hy,rfl⟩
    rw [← ev_self, hr y.val ((group P).det (mats_mem hy))]
    change y.val.det ^ m * MvPolynomial.eval (coord y.val y.val⁻¹) l = 0
    rw [Matrix.inv_eq_right_inv y.val_inv,he y,(hp y).mp hy f hf,mul_zero]
  have h₁ := hpt p hz
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hx
  rw [hr x hd] at h₁
  have hem := (hd.pow m).mul_right_eq_zero.mp h₁
  change MvPolynomial.eval (coord hx.unit.val hx.unit.val⁻¹) l = 0 at hem
  rw [Matrix.inv_eq_right_inv hx.unit.val_inv,he] at hem
  exact hem
end
end InnerFlag

namespace SatakeData.Reverse
noncomputable section
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN

variable {k l : Type} [Field k] [Field l] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {σ τ : Equiv.Perm (Fin n)} {h e a b : Lattice r}

def Dom (D : Finset (Lattice r × Lattice r)) (h a : Lattice r) :=
  ∀ d∈PosRoots D h, 0 ≤ pairing d.1 a

def Orbit (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r) (a b : Lattice r) :=
  ∃ y∈G, y∈Subgroup.normalizer (torGroup G) ∧ Rel (grade w b) (grade w a) y.val

variable [IsAlgClosed k] [IsAlgClosed l]

set_option maxHeartbeats 3000000 in
theorem relReflect (hg : model G w D) {d : Lattice r × Lattice r} (hd : d∈D) :
    ∃ y∈G, y∈Subgroup.normalizer (torGroup G) ∧
      ∀ a, Rel (grade w (a - pairing d.1 a • d.2)) (grade w a) y.val := by
  obtain ⟨ρ,hρ⟩ := hg.weyl_reflect hd
  obtain ⟨Y,hY⟩ := ρ.property
  obtain ⟨y,hy,ey⟩ := Y.property.1
  have hn : normal (mats G) y.val := ey.symm ▸ Y.property
  refine ⟨y,hy,normal_torGroup hn,?_⟩
  intro a i j hij
  rw [ey] at hij
  have hw := hg.coord_entry Y ρ hY hij
  have hh := hρ i a
  rw [hw] at hh
  unfold grade
  rw [pair_right_sub,pair_right_smul,mul_comm (pairing d.1 a)]
  exact hh.symm

set_option maxHeartbeats 3000000 in
theorem reflGain (hg : model G w D) {d : Lattice r × Lattice r}
    (hd : d∈PosRoots D h) (hn : pairing d.1 a < 0) :
    score (grade w h) (grade w a) <
      score (grade w h) (grade w (a - pairing d.1 a • d.2)) := by
  obtain ⟨hd',hpos⟩ := Finset.mem_filter.mp hd
  have hp := (hg.gram_pos h hd').mpr hpos
  have he : score (grade w h) (grade w (a - pairing d.1 a • d.2)) =
      score (grade w h) (grade w a) - pairing d.2 (dualHeight w h) * pairing d.1 a := by
    rw [score,score,pairing_dualHeight,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [grade,pair_right_sub,pair_right_smul]
    ring
  rw [he]
  have hneg := mul_neg_of_pos_of_neg hp hn
  omega

set_option maxHeartbeats 3000000 in
theorem realization (hg : model G w D) (hl : model L u (D.image Prod.swap))
    {y : (M k n)ˣ} (hy : y∈G) (hn : y∈Subgroup.normalizer (torGroup G)) :
    ∃ A : Lattice r ≃ₗ[ℤ] Lattice r, Action w y A := by
  obtain ⟨x,hx,_,hm⟩ := dual_match hg hl hy hn
  obtain ⟨A,ha,_⟩ := match_lattice hg hl hx hy hm
  exact ⟨A,ha⟩

omit [IsAlgClosed k] in
set_option maxHeartbeats 3000000 in
theorem grade_injective (hg : model G w D) : Function.Injective (grade w) := by
  intro x y he
  apply hg.pair_ext
  exact fun i => congrFun he i

omit [IsAlgClosed k] in
set_option maxHeartbeats 3000000 in
theorem Orbit.one (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r) (a : Lattice r) :
    Orbit G w a a := by
  refine ⟨1,G.one_mem,Subgroup.one_mem _,fun i j hij => ?_⟩
  have : i=j := by by_contra h; simp [h] at hij
  rw [this]

omit [IsAlgClosed k] in
set_option maxHeartbeats 3000000 in
theorem Orbit.trans (ha : Orbit G w a b) (hb : Orbit G w b e) : Orbit G w a e := by
  obtain ⟨y,hy,hn,h⟩ := ha
  obtain ⟨x,hx,hm,h'⟩ := hb
  exact ⟨x*y,G.mul_mem hx hy,Subgroup.mul_mem _ hm hn,rel_product h' h⟩

set_option maxHeartbeats 3000000 in
theorem dominant (hg : model G w D) (hl : model L u (D.image Prod.swap)) (h a : Lattice r) :
    ∃ b, Dom D h b ∧ Orbit G w a b := by
  classical
  let s := Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    ∃ b, Orbit G w a b ∧ grade w b = grade w a ∘ π)
  have hs : s.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Orbit.one G w a,rfl⟩⟩
  obtain ⟨π,hπ,hm⟩ := Finset.exists_max_image s (fun ρ => score (grade w h) (grade w a ∘ ρ)) hs
  obtain ⟨b,hb,he⟩ := (Finset.mem_filter.mp hπ).2
  refine ⟨b,?_,hb⟩
  intro d hd
  by_contra! hn
  obtain ⟨y,hy,hyn,hy'⟩ := relReflect hg (Finset.mem_filter.mp hd).1
  have hc : Orbit G w a (b - pairing d.1 b • d.2) :=
    hb.trans ⟨y,hy,hyn,hy' b⟩
  obtain ⟨x,hx,hxn,hx'⟩ := hc
  obtain ⟨ρ,hρ⟩ := WY.nz_perm x.val ((group G).det (mats_mem hx))
  have he' : grade w (b - pairing d.1 b • d.2) = grade w a ∘ ρ :=
    funext fun i => hx' i _ (hρ i)
  have le := hm ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,⟨x,hx,hxn,hx'⟩,he'⟩)
  rw [←he,←he'] at le
  exact le.not_gt (reflGain hg hd hn)

set_option maxHeartbeats 3000000 in
theorem domNonpos (hg : model G w D) (ha : Dom D h a)
    {d : Lattice r × Lattice r} (hd : d∈D) (hne : pairing d.1 h < 0) :
    pairing d.1 a ≤ 0 := by
  have he := ha (-d.1,-d.2) (Finset.mem_filter.mpr ⟨hg.neg_root hd,by
    change 0 < pairing (-d.1) h
    rw [pairing_left_neg]
    omega⟩)
  change 0 ≤ pairing (-d.1) a at he
  rw [pairing_left_neg] at he
  omega

set_option maxHeartbeats 3000000 in
theorem dominant_unique (hg : model G w D) (hl : model L u (D.image Prod.swap))
    (hr : ∀ d∈D,pairing d.1 h≠0) (ha : Dom D h a) (hb : Dom D h b)
    (hor : Orbit G w a b) : a=b := by
  classical
  let P := fun y : (M k n)ˣ =>
    y∈G ∧ y∈Subgroup.normalizer (torGroup G) ∧ Rel (grade w b) (grade w a) y.val
  obtain ⟨y,hy⟩ := hor
  obtain ⟨π,_,hπ⟩ := hg.normal_grade_perm hy.1 hy.2.1
  obtain ⟨x,v,hx,hv,hmax⟩ := maximal_score P (grade w h) ⟨y,_,hy,hπ h⟩
  by_cases ht : x∈torGroup G
  · apply grade_injective hg
    funext i
    obtain ⟨δ,hδ⟩ := WY.nz_perm x.val ((group G).det (mats_mem hx.1))
    have hi : i = δ i := by by_contra hn;exact hδ i ((show T (mats G) _ from ht).2 i _ hn)
    exact (hx.2.2 i i (by simpa only [←hi] using hδ i)).symm
  obtain ⟨A,hA⟩ := realization hg hl hx.1 hx.2.1
  have hab : grade w (A a) = grade w b := rel_unique hx.1 (hA a) hx.2.2
  have hh : grade w (A h) = v := rel_unique hx.1 (hA h) hv
  obtain ⟨d,hd,hneg⟩ := hg.simple_descent h (A h) hr hx.1 hx.2.1 ht (hA h)
  obtain ⟨s,hs⟩ := hg.root_permutation hx.1 hx.2.1 hA
  have hdD := (Finset.mem_filter.mp hd.1).1
  obtain ⟨c,hc⟩ := s.surjective ⟨d,hdD⟩
  have he (e) : pairing d.1 (A e) = pairing c.val.1 e := by
    simpa only [hc] using hs c e
  have heq := grade_injective hg hab
  have hn' : pairing c.val.1 h < 0 := (he h) ▸ hneg
  have hle := domNonpos hg ha c.property hn'
  rw [←he a,heq] at hle
  have hdz := le_antisymm hle (hb _ hd.1)
  obtain ⟨z,hz,hzn,hz'⟩ := relReflect hg hdD
  have hzb := hz' b
  rw [hdz,zero_smul,sub_zero] at hzb
  have hp : P (z*x) := ⟨G.mul_mem hz hx.1,Subgroup.mul_mem _ hzn hx.2.1,
    rel_product hzb hx.2.2⟩
  have le := hmax _ _ hp (rel_product (hz' (A h)) (hA h))
  rw [←hh] at le
  exact False.elim (le.not_gt (reflGain hg hd.1 hneg))


end
end SatakeData.Reverse
namespace SatakeData.Reverse
open LiuWeyl LiuWeyl.WY LiuWeyl.WN
variable {K E : Type} [Field K] [Field E] {n : ℕ} {S : Set (MvPolynomial (Bi n) ℤ)}

def CartanInt (S : Set (MvPolynomial (Bi n) ℤ)) (W : PowerSeries K →+* E)
    (x : (M E n)ˣ) := ICv.good S x ∧ ∀ i, ICv.coord x i ∈ W.range

end SatakeData.Reverse

namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {S : Set (MvPolynomial (Bi n) ℤ)}
    {x y : (M E n)ˣ} {W : PowerSeries K →+* E}

def recov {R : Type} [CommRing R] (c : Fin r → Fin n → ℤ) (v : Fin n → Rˣ) (j : Fin r) :=
  ∏ i, (v i) ^ c j i

set_option maxHeartbeats 3000000 in
lemma recov_map {R T : Type} [CommRing R] [CommRing T] (c : Fin r → Fin n → ℤ)
    (v : Fin n → Rˣ) (φ : R →+* T) (a : Lattice r) :
    φ (∏ j, recov c v j ^ a j : Rˣ).val =
      (∏ j, recov c (fun i => Units.map φ.toMonoidHom (v i)) j ^ a j : Tˣ).val := by
  change (Units.map φ.toMonoidHom _).val = _
  simp only [recov,map_prod,map_zpow]

set_option maxHeartbeats 3000000 in
lemma inv_diag_vals (hx : WY.diag x.val) :
    ∃ v : Fin n → Eˣ, (∀ i, (v i).val = x.val i i) ∧
      (∀ i, (v i).inv = x.inv i i) ∧ WY.diag x.inv := by
  have h (i) : x.val i i * x.inv i i = 1 := by
    have e := congrArg (fun z : M E n => z i i) x.val_inv
    change (x.val * x.inv) i i = (1 : M E n) i i at e
    rwa [diag_eq hx,Matrix.diagonal_mul,Matrix.one_apply_eq] at e
  refine ⟨fun i => ⟨_,_,h i,(mul_comm _ _).trans (h i)⟩,fun _ => rfl,fun _ => rfl,?_⟩
  intro i j ne
  have e := congrArg (fun z : M E n => z i j) x.val_inv
  change (x.val * x.inv) i j = (1 : M E n) i j at e
  rw [diag_eq hx,Matrix.diagonal_mul,Matrix.one_apply_ne ne] at e
  exact (mul_eq_zero.mp e).resolve_left (left_ne_zero_of_mul (show x.val i i*x.inv i i ≠ 0 by rw [h];exact one_ne_zero))

set_option maxHeartbeats 3000000 in
lemma recover_point {G : Subgroup (M E n)ˣ} (hg : model G w D) (hx : x ∈ G)
    (hd : WY.diag x.val) (v : Fin n → Eˣ) (he : ∀ i, (v i).val = x.val i i)
    (c : Fin r → Fin n → ℤ) (hc : ∀ j l, (Pi.single j 1 : Lattice r) l =
      ∑ i, c j i * w i l) (i : Fin n) :
    chi (recov c v) (w i) = v i := by
  obtain ⟨t,ht⟩ := hg.diag_of_comm (mats_mem hx) (fun z => comm_diag hd (tor_diag w z))
  have h (l) : v l = chi t (w l) := by
    apply Units.ext
    rw [he,ht,tor,Matrix.diagonal_apply_eq]
  have et : recov c v = t := by
    funext j
    calc
      _ = chi t (fun l => ∑ i, c j i * w i l) := by simp only [recov,h,chi_combo]
      _ = t j := by rw [←show Pi.single j 1 = _ from funext (hc j)];simp [chi,Pi.single_apply]
  rw [et,h]

set_option maxHeartbeats 3000000 in
lemma recover [IsAlgClosed B] (θ : B →+* E) (hg : model G w D)
    (hs : ∀ z, z∈G ↔ ICv.good S z) (hx : ICv.good S x)
    (hd : WY.diag x.val) (v : Fin n → Eˣ) (he : ∀ i, (v i).val = x.val i i)
    (hv : ∀ i, (v i).inv = x.inv i i)
    (c : Fin r → Fin n → ℤ) (hc : ∀ j l, (Pi.single j 1 : Lattice r) l =
      ∑ i, c j i * w i l) (i : Fin n) :
    chi (recov c v) (w i) = v i := by
  apply Units.ext
  by_contra hn
  letI := θ.toAlgebra
  let t := (chi (recov c v) (w i)).val - (v i).val
  let D₀ := insert t⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin B D₀
  haveI : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let η := A.val.toRingHom
  have inj : Function.Injective η := fun _ _ h => Subtype.ext h
  obtain ⟨y,hy⟩ := ICv.lift A x (fun p => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_range_self p)))
  have hgood : ICv.good S y := (SatakeData.reflect_good η inj y).mp (hy.symm ▸ hx)
  have hval (s u : Fin n) : η (y.val s u) = x.val s u :=
    congrArg (fun g : (M E n)ˣ => g.val s u) hy
  have hinv (s u : Fin n) : η (y.inv s u) = x.inv s u :=
    congrArg (fun g : (M E n)ˣ => g.inv s u) hy
  have hm (l) : y.val l l * y.inv l l = 1 := by
    apply inj
    rw [map_mul,map_one,hval,hinv,←he,←hv,Units.val_inv]
  let u : Fin n → Aˣ := fun l => ⟨_,_,hm l,(mul_comm _ _).trans (hm l)⟩
  have hmap : (fun l => Units.map η.toMonoidHom (u l)) = v :=
    funext fun l => Units.ext ((hval l l).trans (he l).symm)
  let z := (∏ j, recov c u j ^ w i j : Aˣ).val - (u i).val
  have hz : η z = t := by
    unfold z
    rw [map_sub,recov_map,hmap]
    change _ - η (y.val i i) = _
    rw [hval,←he]
    rfl
  obtain ⟨ψ,_⟩ := alg_specialization B A
  have h' : ICv.mp ψ y ∈ G := (hs _).mpr (ICv.go ψ hgood)
  have hd' : WY.diag (ICv.mp ψ y).val := by
    intro l m ne
    change ψ (y.val l m) = 0
    rw [show y.val l m = 0 from inj (by rw [hval,hd _ _ ne,map_zero]),map_zero]
  have hzero : ψ z = 0 := by
    unfold z
    rw [map_sub,recov_map,sub_eq_zero]
    exact congrArg Units.val (recover_point hg h' hd'
      (fun l => Units.map ψ.toMonoidHom (u l)) (fun _ => rfl) c hc i)
  let v' : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hu : z * v' = 1 := inj (by rw [map_mul,hz,map_one];exact mul_inv_cancel₀ (sub_ne_zero.mpr hn))
  have hh := congrArg ψ hu
  rw [map_mul,hzero,zero_mul,map_one] at hh
  exact zero_ne_one hh
end
end InnerFlag

namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {S : Set (MvPolynomial (Bi n) ℤ)}
    {x y : (M E n)ˣ} {W : PowerSeries K →+* E}

set_option maxHeartbeats 3000000 in
lemma frac_value (t : Eˣ) (ht : W PowerSeries.X = t.val)
    (u : Eˣ) (hu : u.val ∈ Subfield.closure (Set.range W)) :
    ∃ (a : ℤ) (l : (PowerSeries K)ˣ), u = t ^ a * Units.map W.toMonoidHom l := by
  classical
  change u.val ∈ Subfield.closure (W.range : Set E) at hu
  rw [Subfield.mem_closure_iff,Subring.closure_eq] at hu
  obtain ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,e⟩ := hu
  have hb : b ≠ 0 := fun h => u.ne_zero (by simpa [h] using e.symm)
  have hc : c ≠ 0 := fun h => u.ne_zero (by simpa [h] using e.symm)
  let U := fun f : PowerSeries K => PowerSeries.Unit_of_divided_by_X_pow_order f
  have he (f : PowerSeries K) (hf : f ≠ 0) :
      W f = t.val ^ f.order.toNat * W (U f).val := by
    rw [←ht,←map_pow,←map_mul,show (U f).val = f.divXPowOrder from
      PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hf,PowerSeries.X_pow_order_mul_divXPowOrder]
  refine ⟨(b.order.toNat : ℤ)-c.order.toNat, U b / U c,?_⟩
  apply Units.ext
  rw [←e,he b hb,he c hc,zpow_sub,zpow_natCast,zpow_natCast,map_div,Units.val_mul,Units.val_div_eq_div_val,
    Units.val_mul,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  change _ = _ * (W (U b).val / W (U c).val)
  rw [←div_eq_mul_inv,div_mul_div_comm]

set_option maxHeartbeats 3000000 in
lemma factor_diag [IsAlgClosed B] (θ : B →+* E) (hg : model G w D)
    (hs : ∀ z, z∈G ↔ ICv.good S z) (hx : ICv.good S x)
    (hd : WY.diag x.val) (t : Eˣ) (ht : W PowerSeries.X = t.val)
    (hxW : ∀ i j, x.val i j ∈ Subfield.closure (Set.range W)) :
    ∃ a : Lattice r, CartanInt S W (x*(diagUnit w a t)⁻¹) := by
  let Z := Subfield.closure (Set.range W)
  obtain ⟨v,he,hv,hdi⟩ := inv_diag_vals hd
  choose c hc using fun j => hg.2.2.2.1 (Pi.single j 1)
  have ht₀ (i) := recover θ hg hs hx hd v he hv c hc i
  let z := recov c v
  have hz (j) : (z j).val ∈ Z := by
    change Units.coeHom E (∏ i, v i ^ c j i) ∈ Z
    rw [map_prod]
    simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val]
    exact prod_mem fun i _ => Z.zpow_mem (show (v i).val ∈ Z by rw [he];exact hxW i i) _
  choose a l hl using fun j => frac_value t ht (z j) (hz j)
  let ψ := Units.map W.toMonoidHom
  let m (i) := ∏ j, l j ^ w i j
  have hval (i) : v i = t ^ grade w a i * ψ (m i) := by
    have hi' : chi z (w i) = v i := ht₀ i
    rw [←hi']
    simp only [chi,hl, mul_zpow,Finset.prod_mul_distrib,SatakeData.grade,pairing,SatakeData.zpow_sum,m,ψ,map_prod,map_zpow]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm (w i j),zpow_mul]
  let Q := x*(diagUnit w a t)⁻¹
  have heq : Q.val = Matrix.diagonal (fun i => W (m i).val) := by
    change x.val * Matrix.diagonal (fun i => (t⁻¹ ^ grade w a i).val) = _
    rw [diag_eq hd, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← he,hval, inv_zpow,←Units.val_mul,mul_comm (t ^ _),mul_assoc,mul_inv_cancel,mul_one]
    rfl
  have hinv : Q.inv = Matrix.diagonal (fun i => W (m i).inv) := by
    have hh : Q.val * Matrix.diagonal (fun i => W (m i).inv) = 1 := by
      rw [heq,Matrix.diagonal_mul_diagonal]
      simp only [←map_mul,Units.val_inv,map_one]
      exact Matrix.diagonal_one
    exact left_inv_eq_right_inv Q.inv_val hh
  let _ := θ.toAlgebra
  refine ⟨a,ICv.div θ S G hs hx (hg.diagUnit_good S hs θ a t),?_⟩
  change ∀ i, ICv.coord Q i ∈ W.range
  rintro ⟨_|_,i,j⟩
  · change Q.inv i j ∈ W.range
    rw [hinv]
    by_cases e : i=j
    · subst j;rw [Matrix.diagonal_apply_eq];exact ⟨_,rfl⟩
    rw [Matrix.diagonal_apply_ne _ e];exact zero_mem _
  change Q.val i j ∈ W.range
  rw [heq]
  by_cases e : i=j
  · subst j;rw [Matrix.diagonal_apply_eq];exact ⟨_,rfl⟩
  rw [Matrix.diagonal_apply_ne _ e];exact zero_mem _
end
end InnerFlag

noncomputable section
namespace InnerFlag
open LiuWeyl LiuWeyl.WG LiuWeyl.WC LiuWeyl.WY LiuWeyl.WN SatakeData
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
set_option maxHeartbeats 3000000 in
private lemma spec (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [Nontrivial A]
    [Algebra K A] [Algebra.FiniteType K A] : Nonempty (A →ₐ[K] K) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let t : A ⧸ m →ₐ[K] K := IsAlgClosed.lift
  let φ := t.comp (Ideal.Quotient.mkₐ K m)
  exact ⟨φ⟩

set_option maxHeartbeats 3000000 in
lemma good_point [IsAlgClosed K] [Algebra K E] {S : Set (MvPolynomial (Bi n) ℤ)}
    {G : Subgroup (M K n)ˣ} (hG : ∀ x, x ∈ G ↔ ICv.good S x)
    {x : (M E n)ˣ} (hx : ICv.good S x) : WG.point (mats G) x.val := by
  intro f hf
  by_contra hn
  let y := ev x.val f
  let A := Algebra.adjoin K (insert y⁻¹ (Set.range (ICv.coord x)))
  haveI : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range _).insert _)
  obtain ⟨a,ha⟩ := ICv.lift A x (fun i =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  have ba : ICv.good S a := (reflect_good _ (fun _ _ h => Subtype.ext h) a).mp (ha.symm ▸ hx)
  obtain ⟨φ⟩ := spec K A
  have hz : φ (ev a.val f) = 0 := by
    rw [ev_map,ev_self]
    exact hf _ (mats_mem ((hG _).mpr (ICv.go φ.toRingHom ba)))
  let b : A := ⟨y⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have he : ev a.val f * b = 1 := by
    apply (show Function.Injective A.val from fun _ _ h => Subtype.ext h)
    rw [map_mul,ev_map,map_one]
    change ev (ICv.mp A.val.toRingHom a).val f * y⁻¹ = 1
    rw [ha]
    exact mul_inv_cancel₀ hn
  have hq := congrArg φ he
  rw [map_mul,hz,zero_mul,map_one] at hq
  exact zero_ne_one hq
end InnerFlag
end
noncomputable section
namespace InnerFlag
open LiuWeyl LiuWeyl.WG LiuWeyl.WC LiuWeyl.WY LiuWeyl.WN SatakeData
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
set_option maxHeartbeats 3000000 in
private lemma gauss_field [Infinite E] {T : Subgroup (M E n)ˣ} {a : Fin n → ℤ}
    (hc : WG.closed (mats T)) (hw : co (mats T) a)
    (hu : ∀ p ∈ T, High a 0 p.val → SatakeLeading.upper a p.val)
    {x : (M E n)ˣ} (hx : x ∈ T) (hn : minor a x.val ≠ 0) :
    ∃ u d v : (M E n)ˣ, x = u*d*v ∧ u ∈ T ∧ d ∈ T ∧ v ∈ T ∧
      High a 1 (u.val - 1) ∧ diag d.val ∧ High (-a) 1 (v.val - 1) := by
  obtain ⟨_,_,⟨p,hp,rfl⟩,⟨v,hv,rfl⟩,hph,hv',he⟩ :=
    gauss (group T) hc hw (mats_mem hx) (minor_ne.mp hn)
  obtain ⟨d,hd,hde⟩ := ray_limit (group T) hc hw (mats_mem hp) hph
  have hupp := hu p hp hph
  have hdia : diag d.val := by
    intro i j hij
    rw [hde]
    change p.val i j * (0 : E)^((a i - a j).toNat) = 0
    rcases le_or_gt (a i) (a j) with hl|hl
    · rw [hupp _ _ hij hl,zero_mul]
    rw [zero_pow (by omega : (a i - a j).toNat ≠ 0),mul_zero]
  have he' : High a 1 (p.val - d.val) := by
    intro i j hij
    rw [Matrix.sub_apply,hde]
    change p.val i j - p.val i j * (0 : E)^((a i - a j).toNat) = 0
    rw [show (a i - a j).toNat = 0 by omega,pow_zero,mul_one,sub_self]
  refine ⟨p*d⁻¹,d,v,?_,T.mul_mem hp (T.inv_mem hd),hd,hv,?_,hdia,?_⟩
  · rw [inv_mul_cancel_right]
    exact Units.ext he
  · have hi := (diag_high hdia a).inv d.isUnit
    rw [Matrix.inv_eq_right_inv d.val_inv] at hi
    have hh := he'.mul hi
    rw [add_zero,Matrix.sub_mul,d.val_inv] at hh
    exact hh
  · intro i j hij
    simp only [Pi.neg_apply] at hij
    rw [Matrix.sub_apply,hv' i j (by omega),sub_self]

set_option maxHeartbeats 3000000 in
private lemma subfield_lift (A : Subfield E) {x : (M E n)ˣ} (hx : ∀ i j, x.val i j ∈ A) :
    ∃ y : (M A n)ˣ, ICv.mp A.subtype y = x := by
  let a : M A n := Matrix.of fun i j => ⟨_,hx i j⟩
  have ha : IsUnit a := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro he
    have he' := congrArg A.subtype he
    rw [RingHom.map_det,map_zero] at he'
    exact ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero he'
  exact ⟨ha.unit,Units.ext rfl⟩

set_option maxHeartbeats 3000000 in
private lemma descending (A : Subfield E) (θ : B →+* E) [IsAlgClosed B] [Infinite A]
    {T : Subgroup (M E n)ˣ} {S : Set (MvPolynomial (Bi n) ℤ)}
    (hT : ∀ x, x ∈ T ↔ ICv.good S x)
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} (hG : model G w D)
    (hS : ∀ x, x ∈ G ↔ ICv.good S x) {h : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M E n)ˣ} (hx : ICv.good S x) (ha : ∀ i j, x.val i j ∈ A)
    (hn : minor (grade w h) x.val ≠ 0) :
    ∃ u d v : (M E n)ˣ, x = u*d*v ∧ ICv.good S u ∧ ICv.good S d ∧ ICv.good S v ∧
      (∀ i j, u.val i j ∈ A) ∧ (∀ i j, d.val i j ∈ A) ∧ (∀ i j, v.val i j ∈ A) ∧
      High (grade w h) 1 (u.val - 1) ∧ diag d.val ∧ High (-grade w h) 1 (v.val - 1) := by
  let U := T.comap (ICv.mp A.subtype)
  have hU (z) : z ∈ U ↔ ICv.good S z :=
    (hT _).trans (reflect_good A.subtype A.subtype_injective z)
  have hw : co (mats U) (grade w h) := by
    intro c
    suffices diagUnit w h c ∈ U from mats_mem this
    change ICv.mp A.subtype (diagUnit w h c) ∈ T
    rw [diagUnit_map]
    exact (hT _).mpr (hG.diagUnit_good S hS θ h _)
  have hhigh (p) (hp : p ∈ U) (hh : High (grade w h) 0 p.val) :
      SatakeLeading.upper (grade w h) p.val := by
    have hu : High (grade w h) 0 (ICv.mp A.subtype p).val := by
      intro i j hij
      change A.subtype (p.val i j) = 0
      rw [hh i j hij,map_zero]
    have hh' := upper_high hG hr θ hS ((hT _).mp hp) hu
    intro i j hij hl
    exact A.subtype_injective (by rw [map_zero]; exact hh' i j hij hl)
  obtain ⟨y,hy⟩ := subfield_lift A ha
  have hym : y ∈ U := (hT _).mpr (hy.symm ▸ hx)
  have hyn : minor (grade w h) y.val ≠ 0 := by
    intro he
    apply hn
    rw [←hy]
    change minor (grade w h) (y.val.map A.subtype) = 0
    rw [←map_minor,he,map_zero]
  obtain ⟨u,d,v,he,hu,hd,hv,hu',hd',hv'⟩ :=
    gauss_field (closed_of_good hU) hw hhigh hym hyn
  have high (a : Fin n → ℤ) (t : (M A n)ˣ) (hm : High a 1 (t.val - 1)) :
      High a 1 ((ICv.mp A.subtype t).val - 1) := by
    intro i j hij
    change (A.subtype.mapMatrix t.val - 1) i j = 0
    rw [←map_one A.subtype.mapMatrix,←map_sub]
    change A.subtype ((t.val - 1) i j) = 0
    rw [hm i j hij,map_zero]
  refine ⟨ICv.mp A.subtype u, ICv.mp A.subtype d, ICv.mp A.subtype v,?_,
    (hT _).mp hu, (hT _).mp hd, (hT _).mp hv, fun i j => (u.val i j).property,
    fun i j => (d.val i j).property,fun i j => (v.val i j).property,
    high _ u hu',?_,high _ v hv'⟩
  · rw [←hy,he,map_mul,map_mul]
  · intro i j hij
    change A.subtype (d.val i j) = 0
    rw [hd' i j hij,map_zero]

set_option maxHeartbeats 3000000 in
private lemma high_split {a : Fin n → ℤ} {x : M E n} (hx : High a 1 (x - 1)) :
    High a 0 x ∧ Lower (-a) x ∧ minor a x = 1 := by
  have he (i j : Fin n) (le : a i ≤ a j) : x i j = (1 : M E n) i j :=
    sub_eq_zero.mp (hx i j (by omega))
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rw [he i j (by omega),Matrix.one_apply_ne (fun e => by subst j;omega)]
  · intro i j hij
    simp only [Pi.neg_apply] at hij
    exact he i j (by omega)
  · have ht : Lower a x.transpose := by
      intro i j hij
      rw [Matrix.transpose_apply,he j i hij]
      simp [Matrix.one_apply,eq_comm]
    have em : minor a x.transpose = minor a x := by
      unfold minor
      exact Finset.prod_congr rfl fun _ _ => Matrix.det_transpose _
    exact em.symm.trans ht.minor_eq_one

set_option maxHeartbeats 3000000 in
lemma gauss_max [Infinite K] [IsAlgClosed B] (P : PlaceData K E n) (θ : B →+* E)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r}
    {G : Subgroup (M B n)ˣ} (hG : model G w D)
    (hS : ∀ x, x ∈ G ↔ ICv.good P.S x) {h : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M E n)ˣ} (hx : ICv.good P.S x) (ha : ∀ i j, x.val i j ∈ P.A)
    (hn : minor (grade w h) x.val ≠ 0)
    (hm : ∀ a b : (M K n)ˣ, ICv.good P.S a → ICv.good P.S b →
      ∃ z ∈ P.O, minor (grade w h) ((ICv.mp P.ρ a).val * x.val * (ICv.mp P.ρ b).val) =
        minor (grade w h) x.val * z) :
    ∃ u d v : (M E n)ˣ, x = u*d*v ∧ ICv.good P.S u ∧ ICv.good P.S d ∧ ICv.good P.S v ∧
      (∀ i j, u.val i j ∈ P.A) ∧ (∀ i j, d.val i j ∈ P.A) ∧ (∀ i j, v.val i j ∈ P.A) ∧
      High (grade w h) 1 (u.val - 1) ∧ diag d.val ∧ High (-grade w h) 1 (v.val - 1) ∧
      (∀ a : (M K n)ˣ, ICv.good P.S a →
        minor (grade w h) ((ICv.mp P.ρ a).val * u.val) ∈ P.O) ∧
      (∀ a : (M K n)ˣ, ICv.good P.S a →
        minor (grade w h) (v.val * (ICv.mp P.ρ a).val) ∈ P.O) := by
  let A := Subfield.closure (Set.range W)
  let f : PowerSeries K → A := fun z => ⟨W z, Subfield.subset_closure (Set.mem_range_self z)⟩
  haveI : Infinite (PowerSeries K) := Infinite.of_injective (PowerSeries.C (R := K)) PowerSeries.C_injective
  haveI : Infinite A := Infinite.of_injective f (fun _ _ he => hi (congrArg Subtype.val he))
  have h1 : ICv.good P.S (1 : (M K n)ˣ) := by
    apply (reflect_good P.ρ P.ρ.injective _).mp
    rw [map_one]
    exact (P.good _).mp P.Q.one_mem
  rw [hA] at ha ⊢
  obtain ⟨u,d,v,he,hu,hd,hv,hu',hd',hv',hup,hdiag,hvl⟩ :=
    descending A θ P.good hG hS hr hx ha hn
  refine ⟨u,d,v,he,hu,hd,hv,hu',hd',hv',hup,hdiag,hvl,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,hz'⟩ := hm a 1 ha h1
    have hright : High (-grade w h) 0 (d.val * v.val) := by
      simpa only [add_zero] using
        (diag_high hdiag _).mul (high_split hvl).1
    have hem : x.val = u.val * (d.val*v.val) := by
      rw [he,mul_assoc]
      rfl
    rw [map_one,Units.val_one,Matrix.mul_one,hem,←Matrix.mul_assoc,minor_right hright,
      minor_right hright,(high_split hup).2.2,one_mul,mul_comm _ z] at hz'
    have hn' : minor (grade w h) (d.val*v.val) ≠ 0 := by
      rw [hem,minor_right hright,(high_split hup).2.2,one_mul] at hn
      exact hn
    rwa [mul_right_cancel₀ hn' hz']
  · intro a ha
    obtain ⟨z,hz,hz'⟩ := hm 1 a h1 ha
    have hleft : High (grade w h) 0 (u.val*d.val) := by
      simpa only [add_zero] using
        (high_split hup).1.mul (diag_high hdiag _)
    have hem : x.val = u.val*d.val*v.val := by rw [he]; rfl
    have hl : Lower (grade w h) v.val := by
      simpa only [neg_neg] using (high_split hvl).2.1
    rw [map_one,Units.val_one,Matrix.one_mul,hem,Matrix.mul_assoc (u.val*d.val),
      hleft.minor_mul,hleft.minor_mul,hl.minor_eq_one,mul_one] at hz'
    have hn' : minor (grade w h) (u.val*d.val) ≠ 0 := by
      rw [hem,hleft.minor_mul,hl.minor_eq_one,mul_one] at hn
      exact hn
    rwa [mul_left_cancel₀ hn' hz']
end InnerFlag
end

namespace InnerFlag
noncomputable section
open SatakeData LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
  {G : Subgroup (M B n)ˣ} {G₀ : Subgroup (M K n)ˣ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)} {v : Fin n → ℤ}

set_option maxHeartbeats 3000000 in
lemma co_ks (α : K →+* B) (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    (hk : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hG : model G w D) (a : Lattice r) :
    co (mats G₀) (grade w a) := by
  intro c
  apply mats_mem (x:=diagUnit w a c)
  rw [hk,← reflect_good α α.injective,← hS,diagUnit_map]
  apply of_mem_mats
  exact hG.grade_co a _

set_option maxHeartbeats 3000000 in
lemma diag_push {R : Type} [CommRing R] (f : R →+* E)
    {x : (Matrix (Fin n) (Fin n) R)ˣ} (hx : ∀ i j, i ≠ j → x.val i j = 0) :
    WY.diag (ICv.mp f x).val := by
  intro i j hij
  exact (congrArg f (hx i j hij)).trans (map_zero f)

set_option maxHeartbeats 3000000 in
lemma reduce_diag {A : Type} [CommRing A] (ι : A →+* B) (hi : Function.Injective ι)
    (φ : A →+* K) {x : (Matrix (Fin n) (Fin n) A)ˣ}
    (hd : WY.diag (ICv.mp ι x).val) : WY.diag (ICv.mp φ x).val := by
  apply diag_push
  intro i j hij
  exact hi ((hd i j hij).trans (map_zero ι).symm)

set_option maxHeartbeats 3000000 in
lemma reduce_high {A : Type} [CommRing A] (ι : A →+* B) (hi : Function.Injective ι)
    (φ : A →+* K) {x : (Matrix (Fin n) (Fin n) A)ˣ}
    (hd : High v 0 (ICv.mp ι x).val) : High v 0 (ICv.mp φ x).val := by
  intro i j hij
  exact (congrArg φ (hi ((hd i j hij).trans (map_zero ι).symm) : x.val i j = 0)).trans (map_zero φ)

set_option maxHeartbeats 3000000 in
lemma reduce_conj {A : Type} [CommRing A] (ι : A →+* B) (hi : Function.Injective ι)
    (φ : A →+* K) (l : K →+* A) (hl : ∀ c, φ (l c) = c)
    (hS : ∀ x, x ∈ G ↔ ICv.good S x) (hk : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    {x y : (Matrix (Fin n) (Fin n) A)ˣ}
    (hx : ICv.mp φ x ∈ G₀) (hy : ICv.mp φ y ∈ G₀)
    (hd : ∀ t, WY.T (mats G) t → WY.T (mats G) ((ICv.mp ι x).val * t * (ICv.mp ι y).val)) :
    ∀ t, WY.T (mats G₀) t → WY.T (mats G₀) ((ICv.mp φ x).val * t * (ICv.mp φ y).val) := by
  rintro _ ⟨⟨t,ht,rfl⟩,htd⟩
  refine ⟨mats_mem (G₀.mul_mem (G₀.mul_mem hx ht) hy),?_⟩
  have hf : ICv.mp φ (ICv.mp l t) = t := Units.ext (by ext i j;exact hl _)
  have hm : ICv.mp ι (ICv.mp l t) ∈ G :=
    (hS _).mpr (ICv.go ι (ICv.go l ((hk t).mp ht)))
  have he : WY.diag (ICv.mp ι (ICv.mp l t)).val := by
    apply diag_push
    intro i j hij
    exact (congrArg l (htd i j hij)).trans (map_zero l)
  have hd' : WY.diag (ICv.mp ι (x * ICv.mp l t * y)).val := by
    rw [map_mul,map_mul]
    exact (hd _ ⟨mats_mem hm,he⟩).2
  have hg := reduce_diag ι hi φ hd'
  rw [map_mul,map_mul,hf] at hg
  exact hg

set_option maxHeartbeats 3000000 in
lemma bruhat_ks [IsAlgClosed K] (α : K →+* B) (hS : ∀ x, x ∈ G ↔ ICv.good S x)
    (hk : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hb : Bruhat (mats G) v) : Bruhat (mats G₀) v := by
  let _ := α.toAlgebra
  rintro _ ⟨x,hx,rfl⟩
  have hx' : ICv.mp α x ∈ G := (hS _).mpr (ICv.go α ((hk x).mp hx))
  obtain ⟨_,_,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,hp',hq',⟨⟨z,hz,rfl⟩,hn,hn'⟩,he⟩ :=
    hb _ (mats_mem hx')
  let F := Set.range (ICv.coord p) ∪ Set.range (ICv.coord q) ∪ Set.range (ICv.coord z)
  let A := Algebra.adjoin K F
  have hF : F.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite hF
  let l := algebraMap K A
  let ι := A.val.toRingHom
  have hi : Function.Injective ι := fun _ _ h => Subtype.ext h
  obtain ⟨a,ha⟩ := ICv.lift A p (fun i => Algebra.subset_adjoin (Or.inl (Or.inl (Set.mem_range_self i))))
  obtain ⟨b,hb'⟩ := ICv.lift A q (fun i => Algebra.subset_adjoin (Or.inl (Or.inr (Set.mem_range_self i))))
  obtain ⟨c,hc⟩ := ICv.lift A z (fun i => Algebra.subset_adjoin (Or.inr (Set.mem_range_self i)))
  obtain ⟨φ,hφ⟩ := alg_specialization K A
  rw [← ha] at hp hp' he
  rw [← hb'] at hq hq' he
  rw [← hc] at hz hn hn' he
  have spec {d : (Matrix (Fin n) (Fin n) A)ˣ} (hd : ICv.mp ι d ∈ G) : ICv.mp φ d ∈ G₀ :=
    (hk _).mpr (ICv.go φ ((reflect_good ι hi _).mp ((hS _).mp hd)))
  have hm : ICv.mp φ c ∈ G₀ := spec hz
  refine ⟨_,_,_,mats_mem (spec hp),mats_mem (spec hq),reduce_high ι hi φ hp',
    reduce_high ι hi φ hq',⟨mats_mem hm,?_,?_⟩,?_⟩
  · rw [← Matrix.coe_units_inv,← map_inv]
    rw [← Matrix.coe_units_inv,← map_inv] at hn
    exact reduce_conj ι hi φ l hφ hS hk hm (by rw [map_inv];exact G₀.inv_mem hm) hn
  · rw [← Matrix.coe_units_inv,← map_inv]
    rw [← Matrix.coe_units_inv,← map_inv] at hn'
    exact reduce_conj ι hi φ l hφ hS hk (by rw [map_inv]; exact G₀.inv_mem hm) hm hn'
  · have hh : ICv.mp l x = a*c*b := by
      apply Units.ext
      ext i j
      have h₁ : ICv.mp ι (a*c*b) = ICv.mp ι a * ICv.mp ι c * ICv.mp ι b := by rw [map_mul,map_mul]
      exact (congrArg (fun m : M B n => m i j) he).trans
        (congrArg (fun m : (M B n)ˣ => m.val i j) h₁.symm)
    have hx'' : ICv.mp φ (ICv.mp l x) = x := Units.ext (by ext i j;exact hφ _)
    rw [← hx'',hh,map_mul,map_mul]
    rfl


set_option maxHeartbeats 3000000 in
lemma finite_mixed [Algebra K E] (V : Submodule K E) (hv : V.FG) (p : WG.P E n) :
    ∃ U : Submodule K E, U.FG ∧ ∀ x : M E n, (∀ i j, x i j ∈ V) → WG.ev x p ∈ U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨_,Submodule.fg_span (Set.finite_singleton c),fun x _ => ?_⟩
    rw [WG.ev_self,MvPolynomial.eval_C]
    exact Submodule.subset_span (Set.mem_singleton _)
  | add p q hp hq =>
    obtain ⟨U,hu,hp⟩ := hp
    obtain ⟨W,hw,hq⟩ := hq
    refine ⟨_,hu.sup hw,fun x hx => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hp _ hx) (hq _ hx)
  | mul_X p i hp =>
    obtain ⟨U,hu,hp⟩ := hp
    refine ⟨_,hu.mul hv,fun x hx => ?_⟩
    rw [map_mul]
    apply Submodule.mul_mem_mul (hp _ hx)
    rw [WG.ev_self,MvPolynomial.eval_X]
    exact hx _ _

set_option maxHeartbeats 3000000 in
lemma max_mixed [Algebra K E] (G' : Set (M K n)) (hg : GroupData G')
    (O : ValuationSubring E) (hO : ∀ z, algebraMap K E z ∈ O)
    (v : Fin n → ℤ) (x : M E n) (hx : WG.point G' x) (hx' : IsUnit x) :
    ∃ a∈G', ∃ b∈G', let y := a.map (algebraMap K E) * x * b.map (algebraMap K E)
                    minor v y ≠ 0 ∧ ∀ g∈G', ∀ f∈G', ∃ q∈O,
                     minor v (g.map (algebraMap K E) * y * f.map (algebraMap K E)) =
                       minor v y * q := by
  let f (y z : M K n) := y.map (algebraMap K E) * x * z.map (algebraMap K E)
  let Y := {t : E | ∃ a∈G', ∃ b∈G', t = minor v (f a b)}
  have hne : ∃ t∈Y, t ≠ 0 := by
    obtain ⟨a,ha,hm⟩ := move_open hg v x hx hx'
    exact ⟨_,⟨1,hg.one,a,ha,rfl⟩,by
      simpa only [f,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul] using minor_ne.mpr hm⟩
  let V := Submodule.span K (Set.range (WG.coords x))
  have hf : V.FG := Submodule.fg_span (Set.finite_range _)
  have hV (a b : M K n) : ∀ i j, f a b i j ∈ V := by
    intro i j
    dsimp only [f]
    rw [Matrix.mul_apply]
    apply Submodule.sum_mem
    intro l _
    rw [Matrix.map_apply,mul_comm,← Algebra.smul_def,Matrix.mul_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro m _
    rw [Matrix.map_apply,← Algebra.smul_def]
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self (m,l)))
  obtain ⟨U,hu,hm⟩ := finite_mixed V hf (cellPoly v (1 : M E n))
  have hfg : (Submodule.span K Y).FG := by
    have : FiniteDimensional K U := Module.Finite.iff_fg.mpr hu
    apply Module.Finite.iff_fg.mp
    apply Submodule.finiteDimensional_of_le (S₂:=U)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,ha,b,hb,rfl⟩
    rw [← minor_ev]
    exact hm _ (hV a b)
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,hm,hM⟩ := finite_max O hO Y hfg hne
  refine ⟨a,ha,b,hb,hm,fun g hg' z hz => ?_⟩
  obtain ⟨q,hq⟩ := hM _ ⟨g*a,(hg.group _ hg').2.2 _ ha,b*z,(hg.group _ hb).2.2 _ hz,rfl⟩
  refine ⟨q.val,q.property,?_⟩
  rw [mul_comm,show a.map (algebraMap K E) * x * b.map (algebraMap K E) = f a b by rfl, hq]
  simp only [f,Matrix.map_mul,Matrix.mul_assoc]


set_option maxHeartbeats 3000000 in
lemma integral_descent [Algebra K E] [IsAlgClosed K] {G' : Set (M K n)}
    (hg : GroupData G') (hc : WG.closed G') (hw : co G' v) (hb : Bruhat G' v)
    (O : ValuationSubring E) (hO : ∀ z, algebraMap K E z ∈ O)
    {x : M E n} (hx : WG.point G' x) (hl : Lower v x)
    (hf : ∀ s ∈ G', minor v (x * s.map (algebraMap K E)) ∈ O) :
    ∀ i j, x i j ∈ O := by
  obtain ⟨L,_,_,q,V,hq,hqz⟩ := valuative_specialization O.toSubring.subtype
    (IsLocalRing.residue O) (fun x hx => by
      have he : x = 0 := Subtype.ext hx
      rw [he,map_zero])
  have hq' (z : E) (hz : z ∈ O) : q z ∈ V := hq ⟨z,hz⟩
  have hd (z : E) (hz : q z ∈ V) : z ∈ O := by
    by_contra h
    obtain ⟨ha,hb⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      (O.inv_mem_nonunits_iff.mpr (Or.inr h))
    have he : q z⁻¹ ∈ V.nonunits := hqz ⟨_,ha⟩ ((IsLocalRing.residue_eq_zero_iff (R:=↥O) _).mpr hb)
    rw [map_inv₀,V.inv_mem_nonunits_iff] at he
    exact he.elim (fun hq₀ => h ((q.injective (hq₀.trans (map_zero q).symm)).symm ▸ O.zero_mem))
      (fun h₀ => h₀ hz)
  let _ := (q.comp (algebraMap K E)).toAlgebra
  let t : E →ₐ[K] L := { q with commutes' := fun z => rfl }
  have hl' : Lower v (x.map q) := by
    intro i j hij
    rw [Matrix.map_apply,hl i j hij]
    exact congrArg (fun A : M L n => A i j) (Matrix.map_one q (map_zero q) (map_one q))
  have hf' : ∀ s ∈ G', minor v (x.map q * s.map (algebraMap K L)) ∈ V := by
    intro s hs
    have hh := hq' _ (hf s hs)
    rw [map_minor,Matrix.map_mul] at hh
    exact hh
  intro i j
  exact hd _ (integral_lower hg hc hw hb V (fun z => hq' _ (hO z)) (x.map q)
    (WG.point_map hx t) hl' hf' i j)


def trG (H : Set (M K n)) := {x : M K n | x.transpose ∈ H}

section
variable {H : Set (M K n)}

set_option maxHeartbeats 3000000 in
lemma trG_group (h : GroupData H) : GroupData (trG H) := by
  constructor
  · change (1 : M K n).transpose ∈ H
    rw [Matrix.transpose_one]
    exact h.one
  intro x hx
  have hh := h.group x.transpose hx
  refine ⟨(Matrix.isUnit_transpose x).mp hh.1,?_,?_⟩
  · change x⁻¹.transpose ∈ H
    rw [Matrix.transpose_nonsing_inv]
    exact hh.2.1
  · intro y hy
    change (x*y).transpose ∈ H
    rw [Matrix.transpose_mul]
    exact (h.group y.transpose hy).2.2 _ hx

set_option maxHeartbeats 3000000 in
lemma trG_torus {x : M K n} (hx : WY.T (trG H) x) : WY.T H x.transpose :=
  ⟨hx.1,fun i j hij => hx.2 j i hij.symm⟩

set_option maxHeartbeats 3000000 in
lemma trG_torus' {x : M K n} (hx : WY.T H x.transpose) : WY.T (trG H) x :=
  ⟨hx.1,fun i j hij => hx.2 j i hij.symm⟩

set_option maxHeartbeats 3000000 in
lemma trG_normal {x : M K n} (hx : WY.normal H x) : WY.normal (trG H) x.transpose := by
  refine ⟨by change x.transpose.transpose ∈ H;rw [Matrix.transpose_transpose];exact hx.1,?_,?_⟩
  · intro y hy
    apply trG_torus'
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose,← Matrix.mul_assoc]
    exact hx.2.2 _ (trG_torus hy)
  · intro y hy
    apply trG_torus'
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose,← Matrix.mul_assoc]
    exact hx.2.1 _ (trG_torus hy)

set_option maxHeartbeats 3000000 in
lemma trG_bruhat (h : Bruhat H (-v)) : Bruhat (trG H) v := by
  have ht {x : M K n} (hx : x ∈ H) : x.transpose ∈ trG H := by
    change x.transpose.transpose ∈ H
    rwa [Matrix.transpose_transpose]
  have hh {x : M K n} (hx : High (-v) 0 x) : High v 0 x.transpose := by
    intro i j hij
    exact hx j i (by simp only [Pi.neg_apply];omega)
  intro x hx
  obtain ⟨p,q,z,hp,hq,hp',hq',hz,he⟩ := h x.transpose hx
  refine ⟨_,_,_,ht hq,ht hp,hh hq',hh hp',trG_normal hz,?_⟩
  have h' := congrArg Matrix.transpose he
  rwa [Matrix.transpose_transpose,Matrix.transpose_mul,Matrix.transpose_mul,←Matrix.mul_assoc] at h'

set_option maxHeartbeats 3000000 in
lemma trG_co (h : co H v) : co (trG H) v := by
  intro t
  change (pt v t).transpose ∈ H
  simpa only [pt,Matrix.diagonal_transpose] using h t

set_option maxHeartbeats 3000000 in
lemma trG_point [Algebra K E] {x : M E n} (hx : WG.point H x) :
    WG.point (trG H) x.transpose := by
  intro f hf
  have he : WG.zero H (MvPolynomial.rename Prod.swap f) := by
    intro z hz
    rw [MvPolynomial.eval_rename]
    exact hf z.transpose (by change z.transpose.transpose ∈ H; rwa [Matrix.transpose_transpose])
  have hh := hx _ he
  rw [WG.ev,MvPolynomial.aeval_rename] at hh
  exact hh

set_option maxHeartbeats 3000000 in
lemma trG_closed (hc : WG.closed H) : WG.closed (trG H) := by
  intro x hx hp
  apply hc _ ((Matrix.isUnit_transpose x).mpr hx)
  have hh : trG (trG H) = H := by
    ext y
    change y.transpose.transpose ∈ H ↔ _
    rw [Matrix.transpose_transpose]
  simpa only [hh] using trG_point hp

set_option maxHeartbeats 3000000 in
lemma trG_minor (v : Fin n → ℤ) (x : M E n) : minor v x.transpose = minor v x := by
  apply Finset.prod_congr rfl
  intro i _
  exact Matrix.det_transpose (principal v i x)

end


open SatakeData.Reverse
section
variable {W : PowerSeries K →+* E} {T : Subgroup (M E n)ˣ} {x y : (M E n)ˣ}

set_option maxHeartbeats 3000000 in
lemma cInt_mul (ht : ∀ z, z ∈ T ↔ ICv.good S z)
    (hx : CartanInt S W x) (hy : CartanInt S W y) : CartanInt S W (x*y) := by
  refine ⟨(ht _).mp (T.mul_mem ((ht _).mpr hx.1) ((ht _).mpr hy.1)),?_⟩
  rintro ⟨_|_,i,j⟩
  · exact mat_mul_mem W.range (x:=y.inv) (y:=x.inv)
      (fun a b => hy.2 (false,a,b)) (fun a b => hx.2 (false,a,b)) i j
  · exact mat_mul_mem W.range (x:=x.val) (y:=y.val)
      (fun a b => hx.2 (true,a,b)) (fun a b => hy.2 (true,a,b)) i j

set_option maxHeartbeats 3000000 in
lemma cInt_inv (ht : ∀ z, z ∈ T ↔ ICv.good S z)
    (hx : CartanInt S W x) : CartanInt S W x⁻¹ := by
  refine ⟨(ht _).mp (T.inv_mem ((ht _).mpr hx.1)),?_⟩
  rintro ⟨_|_,i,j⟩
  · exact hx.2 (true,i,j)
  · exact hx.2 (false,i,j)

set_option maxHeartbeats 3000000 in
lemma cInt_const {a : (M K n)ˣ} (ha : ICv.good S a) (ρ : K →+* E)
    (hW : ∀ z, W (PowerSeries.C z) = ρ z) : CartanInt S W (ICv.mp ρ a) := by
  refine ⟨ICv.go ρ ha,?_⟩
  rintro ⟨_|_,i,j⟩
  · exact ⟨_,hW (a.inv i j)⟩
  · exact ⟨_,hW (a.val i j)⟩

set_option maxHeartbeats 3000000 in
lemma cInt_unip (hx : ICv.good S x) (hl : High v 1 (x.val-1))
    (hr : ∀ i j, x.val i j ∈ W.range) : CartanInt S W x := by
  refine ⟨hx,?_⟩
  rintro ⟨_|_,i,j⟩
  · exact mat_inv_mem W.range (x:=x) (by decide : (0:ℤ)<1) hl hr i j
  · exact hr i j
end

set_option maxHeartbeats 3000000 in
lemma lower_descent [Algebra K E] [IsAlgClosed K]
    (hk : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hw : co (mats G₀) v)
    (hb : Bruhat (mats G₀) v)
    (O : ValuationSubring E) (hO : ∀ z, algebraMap K E z ∈ O)
    {x : (M E n)ˣ} (hx : ICv.good S x) (hl : High (-v) 1 (x.val - 1))
    (hf : ∀ a : (M K n)ˣ, ICv.good S a →
      minor v (x.val * (ICv.mp (algebraMap K E) a).val) ∈ O) :
    ∀ i j, x.val i j ∈ O := by
  have hll : Lower v x.val := by
    intro i j hij
    apply sub_eq_zero.mp
    exact hl i j (by simp only [Pi.neg_apply];omega)
  apply integral_descent (group G₀) (closed_of_good hk) hw hb O hO (good_point hk hx) hll
  rintro _ ⟨a,ha,rfl⟩
  exact hf a ((hk a).mp ha)

set_option maxHeartbeats 3000000 in
lemma upper_descent [Algebra K E] [IsAlgClosed K]
    (hk : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hw : co (mats G₀) v)
    (hb : Bruhat (mats G₀) (-v))
    (O : ValuationSubring E) (hO : ∀ z, algebraMap K E z ∈ O)
    {x : (M E n)ˣ} (hx : ICv.good S x) (hl : High v 1 (x.val - 1))
    (hf : ∀ a : (M K n)ˣ, ICv.good S a →
      minor v ((ICv.mp (algebraMap K E) a).val * x.val) ∈ O) :
    ∀ i j, x.val i j ∈ O := by
  have hll : Lower v x.val.transpose := by
    intro i j hij
    change x.val j i = _
    rw [show x.val j i = (1 : M E n) j i from sub_eq_zero.mp (hl j i (by omega))]
    exact congrArg (fun A : M E n => A i j) Matrix.transpose_one
  intro i j
  refine integral_descent (trG_group (group G₀)) (trG_closed (closed_of_good hk))
    (trG_co hw) (trG_bruhat hb) O hO (trG_point (good_point hk hx)) hll ?_ j i
  intro s hs
  obtain ⟨a,ha,he⟩ := (show s.transpose ∈ mats G₀ from hs)
  rw [← trG_minor,Matrix.transpose_mul,Matrix.transpose_transpose]
  change minor v (s.transpose.map (algebraMap K E) * x.val) ∈ O
  rw [← he]
  exact hf a ((hk a).mp ha)


open SatakeData.Reverse
set_option maxHeartbeats 3000000 in
lemma geom_gauss [IsAlgClosed K] [IsAlgClosed B] (P : PlaceData K E n)
    (α : K →+* B) (θ : B →+* E)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hW : ∀ z, W (PowerSeries.C z) = P.ρ z)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hAO : P.A ⊓ P.O = W.range)
    (hG : model G w D) (hS : ∀ x, x ∈ G ↔ ICv.good P.S x) {h : Lattice r}
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    {x : (M E n)ˣ} (hx : ICv.good P.S x) (ha : ∀ i j, x.val i j ∈ P.A) :
    ∃ g d l : (M E n)ˣ, x = g*d*l ∧ CartanInt P.S W g ∧ CartanInt P.S W l ∧
      ICv.good P.S d ∧ WY.diag d.val ∧ (∀ i j, d.val i j ∈ P.A) := by


  let _ := P.ρ.toAlgebra
  let G₀ := G.comap (ICv.mp α)
  have hk (z) : z ∈ G₀ ↔ ICv.good P.S z :=
    (hS _).trans (reflect_good α α.injective z)
  have hw := co_ks α hS hk hG h
  have hb := bruhat_ks α hS hk (hG.decomposition h)
  have hb' : Bruhat (mats G₀) (-(grade w h)) := by
    rw [show -grade w h = grade w (-h) by
      ext i
      simp [SatakeData.grade,SatakeData.pairing,Finset.sum_neg_distrib]]
    exact bruhat_ks α hS hk (hG.decomposition (-h))
  have hO (z : K) : algebraMap K E z ∈ O := by
    have hm : P.ρ z ∈ P.A ⊓ P.O := by rw [hAO];exact ⟨_,hW z⟩
    rw [ho] at hm
    exact hm.2
  obtain ⟨_,⟨a,ha',rfl⟩,_,⟨b,hb₀,rfl⟩,hn,hm⟩ :=
    max_mixed (mats G₀) (group G₀) O hO (grade w h) x.val (good_point hk hx) x.isUnit
  let a' := ICv.mp P.ρ a
  let b' := ICv.mp P.ρ b
  have hca : CartanInt P.S W a' := cInt_const ((hk a).mp ha') P.ρ hW
  have hcb : CartanInt P.S W b' := cInt_const ((hk b).mp hb₀) P.ρ hW
  have hy : ICv.good P.S (a'*x*b') := (P.good _).mp (P.Q.mul_mem
    (P.Q.mul_mem ((P.good _).mpr hca.1) ((P.good _).mpr hx)) ((P.good _).mpr hcb.1))
  have hyA : ∀ i j, (a'*x*b').val i j ∈ P.A := by
    have hl {z} (hz : CartanInt P.S W z) : ∀ i j, z.val i j ∈ P.A := by
      intro i j
      have h₀ : z.val i j ∈ W.range := hz.2 (true,i,j)
      rw [←hAO] at h₀
      exact h₀.1
    exact mat_mul_mem P.A (mat_mul_mem P.A (hl hca) ha) (hl hcb)
  obtain ⟨u,d,v,he,hu,hd,hv,ua,da,va,hU,hdg,hV,up,vp⟩ :=
    gauss_max P θ W hi hA hG hS hr hy hyA hn (by
      intro l m hl hm'
      rw [ho]
      exact hm _ (mats_mem ((hk _).mpr hl)) _ (mats_mem ((hk _).mpr hm')))
  have uo := upper_descent hk hw hb' O hO hu hU (fun a h => by
    have hh := up a h
    rw [ho] at hh
    exact hh)
  have vo := lower_descent hk hw hb O hO hv hV (fun a h => by
    have hh := vp a h
    rw [ho] at hh
    exact hh)
  have hui : CartanInt P.S W u := cInt_unip hu hU (by
    intro i j
    rw [← hAO,ho]
    exact ⟨ua i j,uo i j⟩)
  have hvi : CartanInt P.S W v := cInt_unip hv hV (by
    intro i j
    rw [← hAO,ho]
    exact ⟨va i j,vo i j⟩)
  refine ⟨a'⁻¹*u,d,v*b'⁻¹,?_,cInt_mul P.good (cInt_inv P.good hca) hui,
    cInt_mul P.good hvi (cInt_inv P.good hcb),hd,hdg,da⟩
  calc
    x = a'⁻¹*(a'*x*b')*b'⁻¹ := by group
    _ = _ := by rw [he];group
end
end InnerFlag


namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN DoubleCoset
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}

set_option maxHeartbeats 3000000 in
lemma cInt_tw (P : PlaceData K E n) (W : PowerSeries K →+* E)
    (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    {x : (M E n)ˣ} (hx : CartanInt P.S W x) :
    CartanInt P.S W (twistMap P.σ P.g x) := by
  refine ⟨(P.good _).mp (P.stable _ ((P.good x).mpr hx.1)),?_⟩
  have hg {z : E} (hz : z ∈ W.range) : P.g z ∈ W.range := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨_,(hwg t).symm⟩
  rintro ⟨_|_,i,j⟩
  · exact hg (hx.2 (false,P.σ.symm i,P.σ.symm j))
  · exact hg (hx.2 (true,P.σ.symm i,P.σ.symm j))

set_option maxHeartbeats 3000000 in
lemma cInt_compact (P : PlaceData K E n) (W : PowerSeries K →+* E)
    (hAO : P.A ⊓ P.O = W.range)
    {x : (M E n)ˣ} (hx : CartanInt P.S W x) (hfx : twistMap P.σ P.g x = x) :
    ∃ b ∈ P.C, b.val = x := by
  have hh (z) : ICv.coord x z ∈ P.A ⊓ P.O := by rw [hAO];exact hx.2 z
  have hm : x ∈ P.H := (P.local_mem x).mpr ⟨hx.1,fun i j => (hh (true,i,j)).1,hfx⟩
  exact ⟨⟨x,hm⟩,(P.compact_mem _).mpr (fun i j =>
    ⟨(hh (true,i,j)).2,(hh (false,i,j)).2⟩),rfl⟩

set_option maxHeartbeats 3000000 in
lemma geom_fix (P : PlaceData K E n) (W : PowerSeries K →+* E)
    (hAO : P.A ⊓ P.O = W.range) (hwg : ∀ z, P.g (W z) = W (PowerSeries.map P.f z))
    (x : P.H) {g d l : (M E n)ˣ} (hg : CartanInt P.S W g) (hl : CartanInt P.S W l)
    (he : x.val = g * d * l) (hd : twistMap P.σ P.g d = d)
    (lang : ∀ z, CartanInt P.S W z → CartanInt P.S W (d⁻¹*z*d) →
      ∃ y, CartanInt P.S W y ∧ CartanInt P.S W (d⁻¹*y*d) ∧ z * twistMap P.σ P.g y = y) :
    ∃ d' : P.H, d'.val = d ∧ x ∈ doubleCoset d' P.C P.C := by
  let F := twistMap P.σ P.g
  have he' : F g * d * F l = g * d * l := by
    have hx : F x.val = x.val := ((P.local_mem _).mp x.property).2.2
    rw [he,map_mul,map_mul,show F d = d from hd] at hx
    exact hx
  let z := g⁻¹ * F g
  have hz : CartanInt P.S W z := cInt_mul P.good (cInt_inv P.good hg) (cInt_tw P W hwg hg)
  have hzc : CartanInt P.S W (d⁻¹ * z * d) := by
    rw [show d⁻¹ * z * d = l * (F l)⁻¹ by
      calc
        _ = d⁻¹*g⁻¹*(F g*d*F l)*(F l)⁻¹ := by dsimp [z]; group
        _ = _ := by rw [he']; group]
    exact cInt_mul P.good hl (cInt_inv P.good (cInt_tw P W hwg hl))
  obtain ⟨y,hy,hcy,ey⟩ := lang z hz hzc
  have e1 : F (g*y) = g*y := by
    rw [map_mul]
    calc
      _ = g * (z * F y) := by dsimp [z]; group
      _ = _ := by rw [show z * F y = y from ey]
  let r := (d⁻¹*y*d)⁻¹*l
  have eh : x.val = (g*y)*d*r := by rw [he]; dsimp [r]; group
  have e2 : F r = r := by
    have hx : F x.val = x.val := ((P.local_mem _).mp x.property).2.2
    rw [eh,map_mul,map_mul,e1,show F d = d from hd] at hx
    exact mul_left_cancel hx
  obtain ⟨a,ha,ea⟩ := cInt_compact P W hAO (cInt_mul P.good hg hy) e1
  obtain ⟨b,hb,eb⟩ := cInt_compact P W hAO (cInt_mul P.good (cInt_inv P.good hcy) hl) e2
  change b.val = r at eb
  rw [← ea,← eb] at eh
  have hdm : d ∈ P.H := by
    rw [show d = a.val⁻¹*x.val*b.val⁻¹ by rw [eh]; group]
    exact P.H.mul_mem (P.H.mul_mem (P.H.inv_mem a.property) x.property) (P.H.inv_mem b.property)
  exact ⟨⟨d,hdm⟩,rfl,mem_doubleCoset.mpr ⟨a,ha,b,hb,Subtype.ext eh⟩⟩
end
end InnerFlag


namespace InnerFlag
noncomputable section
open SatakeData SatakeData.Reverse LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WN
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
  {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
  {D : Finset (Lattice r × Lattice r)} {h : Lattice r}

set_option maxHeartbeats 3000000 in
lemma side_gauss [IsAlgClosed K] [IsAlgClosed B] (P : PlaceData K E n)
    (α : K →+* B) (θ : B →+* E)
    (W : PowerSeries K →+* E) (hi : Function.Injective W)
    (hW : ∀ z, W (PowerSeries.C z) = P.ρ z)
    (hA : P.A = (Subfield.closure (Set.range W)).toSubring)
    (O : ValuationSubring E) (ho : P.O = O.toSubring)
    (hAO : P.A ⊓ P.O = W.range)
    (hG : model G w D) (hS : ∀ x, x ∈ G ↔ ICv.good P.S x)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (t : P.Fˣ) (ht : W PowerSeries.X = t.val.val)
    {x : (M E n)ˣ} (hx : ICv.good P.S x) (ha : ∀ i j, x.val i j ∈ P.A) :
    ∃ (u l : (M E n)ˣ) (e : Lattice r), x = u * element P.F w e t * l ∧
      High (grade w h) 1 (u.val - 1) ∧ CartanInt P.S W l := by
  let _ := P.ρ.toAlgebra
  let G₀ := G.comap (ICv.mp α)
  have hk (z) : z ∈ G₀ ↔ ICv.good P.S z :=
    (hS _).trans (reflect_good α α.injective z)
  have hw := co_ks α hS hk hG h
  have hb := bruhat_ks α hS hk (hG.decomposition h)
  have hO (z : K) : algebraMap K E z ∈ O := by
    have hm : P.ρ z ∈ P.A ⊓ P.O := P.ringLang.const z
    rw [ho] at hm
    exact hm.2
  obtain ⟨_,⟨b,hb₀,rfl⟩,hn,hm⟩ :=
    maximal_minor (group G₀) O hO (grade w h) x.val (good_point hk hx) x.isUnit
  let b' := ICv.mp P.ρ b
  have hcb : CartanInt P.S W b' := cInt_const ((hk b).mp hb₀) P.ρ hW
  have hy : ICv.good P.S (x*b') := (P.good _).mp
    (P.Q.mul_mem ((P.good _).mpr hx) ((P.good _).mpr hcb.1))
  let A := Subfield.closure (Set.range W)
  let f : PowerSeries K → A := fun z => ⟨W z, Subfield.subset_closure (Set.mem_range_self z)⟩
  have : Infinite (PowerSeries K) := Infinite.of_injective (PowerSeries.C (R := K)) PowerSeries.C_injective
  have : Infinite A := Infinite.of_injective f (fun _ _ he => hi (congrArg Subtype.val he))
  have hyA : ∀ i j, (x*b').val i j ∈ A := by
    rw [hA] at ha
    exact mat_mul_mem A.toSubring ha (fun i j => Subfield.subset_closure (hcb.2 (true,i,j)))
  obtain ⟨u,d,v,he,_,hd,hv,_,da,va,hU,hdg,hV⟩ :=
    descending A θ P.good hG hS hr hy hyA (minor_ne.mpr hn)
  have hleft : High (grade w h) 0 (u.val*d.val) := by
    simpa only [add_zero] using
      (high_split hU).1.mul (diag_high hdg _)
  have hl : Lower (grade w h) v.val := by
    simpa only [neg_neg] using (high_split hV).2.1
  have hem : x.val * b'.val = u.val*d.val*v.val := by
    exact congrArg Units.val he
  have vo : ∀ i j, v.val i j ∈ O := by
    apply lower_descent hk hw hb O hO hv hV
    intro a ha'
    obtain ⟨c,hc⟩ := hm _ (mats_mem (G₀.mul_mem hb₀ ((hk a).mpr ha')))
    change c.val * minor (grade w h) (x.val*b'.val) =
      minor (grade w h) (x.val * (ICv.mp P.ρ (b*a)).val) at hc
    rw [map_mul,Units.val_mul,←Matrix.mul_assoc,hem,Matrix.mul_assoc (u.val*d.val),
      hleft.minor_mul,hleft.minor_mul,hl.minor_eq_one,mul_one,mul_comm c.val] at hc
    have hn' : minor (grade w h) (u.val*d.val) ≠ 0 := by
      have h₀ : minor (grade w h) (x.val * b'.val) ≠ 0 := minor_ne.mpr hn
      rwa [hem,hleft.minor_mul,hl.minor_eq_one,mul_one] at h₀
    change minor (grade w h) (v.val * (ICv.mp P.ρ a).val) ∈ O
    rw [← mul_left_cancel₀ hn' hc]
    exact c.property
  have hvi : CartanInt P.S W v := cInt_unip hv hV (by
    intro i j
    rw [← hAO,ho,hA]
    exact ⟨va i j,vo i j⟩)
  obtain ⟨a,haa⟩ := factor_diag θ hG hS hd hdg (upUnit P.F t) ht da
  have hcomm : d * (element P.F w a t)⁻¹ = (element P.F w a t)⁻¹ * d := by
    apply Units.ext
    exact comm_diag hdg (fun i j hij => Matrix.diagonal_apply_ne _ hij)
  let l := d * (element P.F w a t)⁻¹ * v * b'⁻¹
  refine ⟨u,l,a,?_,hU,cInt_mul P.good (cInt_mul P.good haa hvi) (cInt_inv P.good hcb)⟩
  calc
    x = (x*b') * b'⁻¹ := by group
    _ = _ := by rw [he];dsimp [l]; rw [hcomm];group
end
end InnerFlag
