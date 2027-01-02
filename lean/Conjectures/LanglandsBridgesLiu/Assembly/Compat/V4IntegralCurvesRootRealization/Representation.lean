-- Adapted from community proof Conjectures.LanglandsBridges.V4IntegralCurvesRootRealization.Representation.
-- Source revision d0c6131b52d870a2f0a635b560b87052ed12d9b2, original SHA256 026397a5afa8d1af56bc7da44b7c221debddd4b834a97c1f4c5ea06ac1886836.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Relations

namespace MinWeights
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {r : ℕ} {D R : Finset (Xr r × Xr r)} {a b c d : Xr r}

theorem gram_pos (h : ∀ p ∈ R, pairing p.1 p.2 = 2) (hab : (a,b) ∈ R) : 0 < gram R a a := by
  change 0 < ∑ p ∈ R, pairing a p.2 * pairing a p.2
  apply Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
  exact ⟨(a,b),hab,by change 0 < pairing a b * pairing a b; rw [show pairing a b = 2 from h _ hab];decide⟩

theorem gram_eq (h : ∀ p ∈ R, pairing p.1 p.2 = 2)
    (hc : ∀ a ∈ R, ∀ x ∈ R, (reflWeight a.1 a.2 x.1, reflWeight a.2 a.1 x.2) ∈ R) (hab : (a,b) ∈ R) (v : Xr r) :
    2 * gram R v a = pairing b v * gram R a a := by
  have hp := show pairing a b = 2 from h _ hab
  have hq : pairing b a = 2 := (pairing_comm b a).trans hp
  let s : Xr r × Xr r → Xr r × Xr r := fun p => (reflWeight a b p.1,reflWeight b a p.2)
  have hs (p) (hm : p ∈ R) : s p ∈ R := hc _ hab p hm
  have hinv (p) (_ : p ∈ R) : s (s p) = p := by
    simp only [s,reflWeight_sq hp,reflWeight_sq hq]
  have he : gram R v a = pairing b v * gram R a a - gram R v a := by
    change (∑ p ∈ R, pairing a p.2 * pairing v p.2) =
      pairing b v * (∑ p ∈ R, pairing a p.2 * pairing a p.2) -
        (∑ p ∈ R, pairing a p.2 * pairing v p.2)
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_nbij' s s hs hs hinv hinv ?_
    intro p _
    have hz : pairing a (s p).2 = -pairing a p.2 := by
      change pairing a (reflWeight b a p.2) = _
      rw [← adjoint,reflWeight,pair_sub_mul,hp]
      ring
    have hv : pairing v (s p).2 = pairing v p.2 - pairing b v * pairing a p.2 := by
      change pairing v (reflWeight b a p.2) = _
      rw [← adjoint,reflWeight,pair_sub_mul,pairing_comm v b]
    rw [hz,hv]
    ring
  omega



theorem gram_symm (D : Finset (Xr r × Xr r)) (x y : Xr r) : gram D x y = gram D y x := by
  change (∑ p ∈ D, pairing y p.2 * pairing x p.2) = ∑ p ∈ D, pairing x p.2 * pairing y p.2
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem gram_nn (D : Finset (Xr r × Xr r)) (x : Xr r) : 0 ≤ gram D x x := by
  change 0 ≤ ∑ p ∈ D, pairing x p.2 * pairing x p.2
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

def roots (D : Finset (Xr r × Xr r)) := Submodule.span ℤ (↑(D.image Prod.fst) : Set (Xr r))

theorem root_mem (hab : (a,b) ∈ D) : a ∈ roots D :=
  Submodule.subset_span (Finset.mem_image.mpr ⟨(a,b),hab,rfl⟩)

def small (D : Finset (Xr r × Xr r)) (u : Xr r) : Set (Xr r) :=
  {x | x - u ∈ roots D ∧ ∀ p ∈ D, -1 ≤ pairing x p.2 ∧ pairing x p.2 ≤ 1}

variable (hd : ∀ p ∈ D, pairing p.1 p.2 = 2)
  (hc : ∀ a ∈ D, ∀ x ∈ D, (reflWeight a.1 a.2 x.1, reflWeight a.2 a.1 x.2) ∈ D)

include hd hc in
theorem small_exists (u : Xr r) : (small D u).Nonempty := by
  classical
  have h : ∃ n : ℕ, ∃ x : Xr r, x-u ∈ roots D ∧ (gram D x x).toNat = n :=
    ⟨_,u,by rw [sub_self]; exact (roots D).zero_mem,rfl⟩
  obtain ⟨x,hx,hg⟩ := Nat.find_spec h
  have hmin (v : Xr r) (hv : v-u ∈ roots D) : gram D x x ≤ gram D v v := by
    have ht := Nat.find_min' h (m := (gram D v v).toNat) ⟨v,hv,rfl⟩
    have hn := gram_nn D v
    omega
  refine ⟨x,hx,?_⟩
  rintro ⟨a,b⟩ hab
  change -1 ≤ pairing x b ∧ pairing x b ≤ 1
  have ha := root_mem hab
  have h1 := hmin (x+a) (by rw [add_sub_right_comm]; exact (roots D).add_mem hx ha)
  have h2 := hmin (x-a) (by rw [sub_right_comm]; exact (roots D).sub_mem hx ha)
  rw [map_add,gram_symm D (x+a) x,gram_symm D (x+a) a,map_add,map_add,gram_symm D a x] at h1
  rw [map_sub,gram_symm D (x-a) x,gram_symm D (x-a) a,map_sub,map_sub,gram_symm D a x] at h2
  have h3 := gram_eq hd hc hab x
  rw [pairing_comm b x] at h3
  have h4 := gram_pos hd hab
  constructor
  · apply (mul_le_mul_iff_left₀ h4).mp
    linarith
  · apply (mul_le_mul_iff_left₀ h4).mp
    linarith

include hc in
theorem small_reflect (hab : (a,b) ∈ D) {x u : Xr r} (hx : x ∈ small D u) :
    reflWeight a b x ∈ small D u := by
  constructor
  · unfold reflWeight
    rw [sub_right_comm]
    exact (roots D).sub_mem hx.1 ((roots D).smul_mem _ (root_mem hab))
  · rintro ⟨c,d⟩ hcd
    rw [adjoint]
    exact hx.2 _ (hc _ hab _ hcd)

def transport (D : Finset (Xr r × Xr r)) : Xr r →+ Xr r where
  toFun x := ∑ p ∈ D, pairing x p.2 • p.1
  map_zero' := by simp [pairing]
  map_add' x y := by simp only [pair_add,add_smul,Finset.sum_add_distrib]

include hd hc in
theorem eigen (hab : (a,b) ∈ D) :
    ∃ m : ℤ, m ≠ 0 ∧ (2:ℤ) • transport D a = m • a := by
  have hp : pairing a b = 2 := hd _ hab
  have hq : pairing b a = 2 := (pairing_comm b a).trans hp
  let s : Xr r × Xr r → Xr r × Xr r := fun p => (reflWeight a b p.1,reflWeight b a p.2)
  have hs (p) (hm : p ∈ D) : s p ∈ D := hc _ hab p hm
  have hinv (p) (_ : p ∈ D) : s (s p) = p := by
    simp only [s,reflWeight_sq hp,reflWeight_sq hq]
  have he : reflection a b hp (transport D a) = -(transport D a) := by
    change reflection a b hp (∑ p ∈ D, pairing a p.2 • p.1) = -∑ p ∈ D, pairing a p.2 • p.1
    rw [map_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' s s hs hs hinv hinv ?_
    intro p _
    have ht : pairing a (s p).2 = -pairing a p.2 := by
      change pairing a (reflWeight b a p.2) = _
      rw [← adjoint,reflWeight,pair_sub_mul,hp]
      ring
    rw [map_zsmul,ht,neg_smul,neg_neg]
    rfl
  change transport D a - pairing (transport D a) b • a = -(transport D a) at he
  refine ⟨pairing (transport D a) b,?_,?_⟩
  · suffices 0 < pairing (transport D a) b from this.ne'
    change 0 < (height b) (∑ p ∈ D, pairing a p.2 • p.1)
    rw [map_sum]
    simp only [map_zsmul,smul_eq_mul]
    apply Finset.sum_pos'
    · rintro ⟨c,d⟩ hcd
      change 0 ≤ pairing a d * pairing c b
      have h1 := gram_eq hd hc hab c
      have h2 := gram_eq hd hc hcd a
      rw [gram_symm D c a,pairing_comm b c] at h1
      rw [pairing_comm d a] at h2
      have hp1 := gram_pos hd hab
      have hp2 := gram_pos hd hcd
      rcases le_total 0 (pairing a d) with hz|hz
      · exact mul_nonneg hz ((mul_nonneg_iff_of_pos_right hp1).mp
          (by linarith [mul_nonneg hz hp2.le]))
      · exact mul_nonneg_of_nonpos_of_nonpos hz ((mul_le_mul_iff_left₀ hp1).mp
          (by linarith [mul_nonpos_of_nonpos_of_nonneg hz hp2.le]))
    · exact ⟨(a,b),hab,by change 0 < pairing a b * pairing a b; rw [hp];decide⟩
  · rw [two_smul]
    linear_combination (norm := abel) he

theorem annihilator (T : Xr r →+ Xr r)
    (heig : ∀ p ∈ D, ∃ m : ℤ, m ≠ 0 ∧ T p.1 = m • p.1) :
    ∃ (f : Xr r →+ Xr r) (n : ℤ), n ≠ 0 ∧
    (∀ u, T u = 0 → f u = n • u) ∧ (∀ p ∈ D, f p.1 = 0) ∧
    (∀ u (m : ℤ), T u = m • u → ∃ k : ℤ, f u = k • u) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨AddMonoidHom.id _,1,one_ne_zero,fun _ _ => (one_smul ℤ _).symm,
      by simp,fun _ _ _ => ⟨1,(one_smul ℤ _).symm⟩⟩
  | @insert p S _ ih =>
    obtain ⟨m,hm,hp⟩ := heig p (Finset.mem_insert_self _ _)
    obtain ⟨f,n,hn,hf,hS,hk⟩ := ih (fun a ha => heig a (Finset.mem_insert_of_mem ha))
    refine ⟨m • f - T.comp f,m*n,mul_ne_zero hm hn,?_,?_,?_⟩
    · intro u hu
      change m • f u - T (f u) = _
      rw [hf _ hu,map_zsmul,hu,smul_zero,sub_zero,mul_smul]
    · intro q hq
      change m • f q.1 - T (f q.1) = _
      rcases Finset.mem_insert.mp hq with rfl|h
      · obtain ⟨k,h⟩ := hk _ _ hp
        rw [h,map_zsmul,hp,smul_comm,sub_self]
      · rw [hS _ h,map_zero,smul_zero,sub_self]
    · intro u y hy
      obtain ⟨k,h⟩ := hk _ _ hy
      refine ⟨m*k-k*y,?_⟩
      change m • f u - T (f u) = _
      rw [h,map_zsmul,hy,sub_smul,mul_smul,mul_smul]

include hd hc in
theorem separated {x : Xr r} (hx : x ∈ roots D) (h0 : ∀ p ∈ D, pairing x p.2 = 0) :
    x = 0 := by
  let T := (2:ℤ) • transport D
  have heig : ∀ p ∈ D, ∃ m : ℤ, m ≠ 0 ∧ T p.1 = m • p.1 := by
    rintro ⟨a,b⟩ hab
    exact eigen hd hc hab
  obtain ⟨f,n,hn,hf,hS,_⟩ := annihilator T heig
  have ht : T x = 0 := by
    change (2:ℤ) • (∑ p ∈ D, pairing x p.2 • p.1) = 0
    rw [Finset.sum_eq_zero fun p hp => by rw [h0 _ hp,zero_smul],smul_zero]
  have hz : f x = 0 := by
    clear h0 ht
    unfold roots at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact hS p hp
    | zero => exact f.map_zero
    | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
    | smul a b _ hb => rw [map_zsmul,hb,smul_zero]
  rw [hf _ ht] at hz
  exact (smul_eq_zero.mp hz).resolve_left hn

include hd hc in
theorem small_finite (u : Xr r) : (small D u).Finite := by
  classical
  let f : small D u → (↥D → Fin 3) := fun x p =>
    ⟨(pairing x.val p.val.2 + 1).toNat,by have h := (x.property.2 p.val p.property).2; omega⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply separated hd hc
    · simpa using (roots D).sub_mem x.property.1 y.property.1
    · intro p hp
      have ha := congrArg Fin.val (congrFun h ⟨p,hp⟩)
      change (pairing x.val p.2 + 1).toNat = (pairing y.val p.2 + 1).toNat at ha
      have hx := (x.property.2 p hp).1
      have hy := (y.property.2 p hp).1
      change height p.2 (x.val - y.val) = 0
      rw [map_sub]
      change pairing x.val p.2 - pairing y.val p.2 = 0
      omega
  exact Set.finite_coe_iff.mp (Finite.of_injective f hi)

include hd hc in
theorem witnesses :
    ∃ W : Finset (Xr r),
       (∀ x ∈ W, ∀ a ∈ D, -1 ≤ pairing x a.2 ∧ pairing x a.2 ≤ 1) ∧
       (∀ x ∈ W, ∀ a ∈ D, reflWeight a.1 a.2 x ∈ W) ∧
       (∀ x : Xr r, x ∈ Submodule.span ℤ (↑(W ∪ D.image Prod.fst) : Set (Xr r))) := by
  classical
  let e : Fin r → Xr r := fun i => Pi.single i 1
  let B := fun i => (small_finite hd hc (e i)).toFinset
  let W := Finset.univ.biUnion B
  have mem (x : Xr r) : x ∈ W ↔ ∃ i, x ∈ small D (e i) := by
    simp [W,B]
  refine ⟨W,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (mem _).mp hx
    exact hi.2
  · intro x hx
    rintro ⟨a,b⟩ hab
    obtain ⟨i,hi⟩ := (mem _).mp hx
    exact (mem _).mpr ⟨i,small_reflect hc hab hi⟩
  · let U := Submodule.span ℤ (↑(W ∪ D.image Prod.fst) : Set (Xr r))
    have hle : roots D ≤ U := Submodule.span_mono (fun _ hx => Finset.mem_union_right _ hx)
    have he (i : Fin r) : e i ∈ U := by
      obtain ⟨x,hx⟩ := small_exists hd hc (e i)
      have hxu : x ∈ U := Submodule.subset_span (Finset.mem_union_left _ ((mem _).mpr ⟨i,hx⟩))
      simpa using U.sub_mem hxu (hle hx.1)
    intro x
    have eq : x = ∑ i, x i • e i := by
      funext j
      simp [e,Finset.sum_apply,Pi.single_apply]
    rw [eq]
    exact U.sum_mem (fun i _ => U.smul_mem _ (he i))

end
end MinWeights

namespace MinWeights
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Module

variable {r : ℕ} {D : Finset (Xr r × Xr r)}

structure Data (D : Finset (Xr r × Xr r)) : Prop where
  pair : ∀ p ∈ D, pairing p.1 p.2 = 2
  inj : ∀ p ∈ D, ∀ q ∈ D, (p.1 = q.1 ∨ p.2 = q.2) → p = q
  refl : ∀ p ∈ D, ∀ q ∈ D, (reflWeight p.1 p.2 q.1, reflWeight p.2 p.1 q.2) ∈ D
  red : ∀ p ∈ D, ∀ q ∈ D, q.1 ≠ (2:ℤ) • p.1

namespace Data
variable (h : Data D)

def reflect (h : Data D) (p : ↥D) : ↥D ≃ ↥D where
  toFun q := ⟨_,h.refl _ p.property _ q.property⟩
  invFun q := ⟨_,h.refl _ p.property _ q.property⟩
  left_inv _q := Subtype.ext (Prod.ext (reflWeight_sq (h.pair _ p.property) _)
    (reflWeight_sq ((pairing_comm _ _).trans (h.pair _ p.property)) _))
  right_inv _q := Subtype.ext (Prod.ext (reflWeight_sq (h.pair _ p.property) _)
    (reflWeight_sq ((pairing_comm _ _).trans (h.pair _ p.property)) _))

def lattice (h : Data D) : RootPairing ↥D ℤ (Xr r) (Dual ℤ (Xr r)) where
  toLinearMap := Dual.eval ℤ (Xr r)
  root := ⟨fun p => p.val.1, fun p q he => Subtype.ext (h.inj _ p.property _ q.property (.inl he))⟩
  coroot := ⟨fun p => (height p.val.2).toIntLinearMap, by
    intro p q he
    apply Subtype.ext
    apply h.inj _ p.property _ q.property
    right
    funext i
    have eq := LinearMap.congr_fun he (Pi.single i 1)
    change pairing (Pi.single i 1) p.val.2 = pairing (Pi.single i 1) q.val.2 at eq
    simpa [pairing,Pi.single_apply] using eq⟩
  root_coroot_two p := h.pair _ p.property
  reflectionPerm := h.reflect
  reflectionPerm_root _ _ := rfl
  reflectionPerm_coroot p q := by
    apply LinearMap.ext
    intro x
    change pairing x q.val.2 - pairing p.val.1 q.val.2 * pairing x p.val.2 =
      pairing x (reflWeight p.val.2 p.val.1 q.val.2)
    rw [← adjoint,reflWeight,pair_sub_mul,mul_comm]

def rat (x : Xr r) : Fin r → ℚ := fun i => x i
theorem rat_inj : Function.Injective (rat (r:=r)) := by
  intro x y h
  funext i
  have h1 := congrFun h i
  exact Int.cast_injective (α:=ℚ) h1

def V (D : Finset (Xr r × Xr r)) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ (Set.range (fun i : ↥D => rat i.val.1))

def liftRoot (h : Data D) : ↥D ↪ V D :=
  ⟨fun p => ⟨rat p.val.1,Submodule.subset_span ⟨p,rfl⟩⟩,fun p q he =>
    Subtype.ext (h.inj _ p.property _ q.property (.inl (rat_inj (congrArg Subtype.val he))))⟩

def liftForm (b : Xr r) : Dual ℚ (V D) where
  toFun x := ∑ i, x.val i * b i
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_assoc,Finset.mul_sum]

theorem lift_eq (p : ↥D) (b : Xr r) : liftForm b (h.liftRoot p) = (pairing p.val.1 b : ℚ) := by
  change (∑ i, (p.val.1 i : ℚ) * b i) = _
  simp [pairing]

def liftCoroot (h : Data D) : ↥D ↪ Dual ℚ (V D) :=
  ⟨fun p => liftForm p.val.2, by
    intro p q he
    change liftForm (D:=D) p.val.2 = liftForm q.val.2 at he
    apply (h.lattice.pairing_two_two_iff p q).mp
    have e1 := LinearMap.congr_fun he (h.liftRoot p)
    have e2 := LinearMap.congr_fun he (h.liftRoot q)
    rw [h.lift_eq,h.lift_eq] at e1 e2
    change pairing p.val.1 q.val.2 = 2 ∧ pairing q.val.1 p.val.2 = 2
    exact ⟨(Int.cast_injective (α:=ℚ) e1.symm).trans (h.pair _ p.property),
      (Int.cast_injective (α:=ℚ) e2).trans (h.pair _ q.property)⟩⟩

theorem lift_span : Submodule.span ℚ (Set.range h.liftRoot) = ⊤ := by
  apply top_unique
  intro x _
  have hle : V D ≤ (Submodule.span ℚ (Set.range h.liftRoot)).map (V D).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact ⟨h.liftRoot p,Submodule.subset_span ⟨p,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := hle x.property
  exact (Subtype.ext he : y = x) ▸ hy

theorem lift_reflect (p q : ↥D) :
    h.liftRoot q - (pairing q.val.1 p.val.2 : ℚ) • h.liftRoot p =
      h.liftRoot (h.reflect p q) := by
  apply Subtype.ext
  funext i
  change (q.val.1 i : ℚ) - (pairing q.val.1 p.val.2 : ℚ) * p.val.1 i =
    ((q.val.1 i - pairing q.val.1 p.val.2 * p.val.1 i : ℤ) : ℚ)
  simp

def system (h : Data D) : RootPairing ↥D ℚ (V D) (Dual ℚ (V D)) :=
  RootPairing.mk'' (Dual.eval ℚ (V D)) h.liftRoot h.liftCoroot
    (by
      intro p
      change liftForm p.val.2 (h.liftRoot p) = _
      rw [h.lift_eq,h.pair _ p.property]
      norm_num)
    (by
      rintro p _ ⟨q,rfl⟩
      refine ⟨h.reflect p q,?_⟩
      change _ = h.liftRoot q - liftForm p.val.2 (h.liftRoot q) • h.liftRoot p
      rw [h.lift_eq,h.lift_reflect])
    h.lift_span

theorem system_pair (p q : ↥D) : h.system.pairing p q = (pairing p.val.1 q.val.2 : ℚ) :=
  h.lift_eq _ _

instance system_crystal (h : Data D) : h.system.IsCrystallographic :=
  ⟨fun i j => ⟨pairing i.val.1 j.val.2,h.system_pair _ _ |>.symm⟩⟩

instance system_full (h : Data D) : h.system.IsRootSystem := by
  apply RootPairing.isRootSystem_mk''
  exact fun i j => ⟨pairing i.val.1 j.val.2,h.system_pair _ _ |>.symm⟩

theorem four {x y : ℤ} (hxy : x*y = 4) :
    (x = 2 ∧ y = 2) ∨ (x = -2 ∧ y = -2) ∨ (x = 1 ∧ y = 4) ∨ (x = -1 ∧ y = -4) ∨
    (x = 4 ∧ y = 1) ∨ (x = -4 ∧ y = -1) := by
  have hdiv : x.natAbs ∣ 4 := ⟨y.natAbs,by rw [← Int.natAbs_mul,hxy];rfl⟩
  have hl := Nat.le_of_dvd (by decide : 0 < 4) hdiv
  have hm : -4 ≤ x := by omega
  have hp : x ≤ 4 := by omega
  interval_cases x <;> omega

theorem impossible (i j : ↥D) : h.lattice.pairing i j = 1 ∧ h.lattice.pairing j i = 4 → False :=
  fun hh => h.red _ i.property _ j.property ((h.lattice.pairing_one_four_iff i j).mp hh)

theorem impossible' (i j : ↥D) : h.lattice.pairing i j = -1 ∧ h.lattice.pairing j i = -4 → False := by
  intro hh
  have ht := (h.lattice.pairing_neg_one_neg_four_iff i j).mp hh
  apply h.red _ i.property _ (h.reflect j j).property
  change reflWeight j.val.1 j.val.2 j.val.1 = _
  have hhj : reflWeight j.val.1 j.val.2 j.val.1 = -j.val.1 :=
    reflection_self (h.pair _ j.property)
  change j.val.1 = (-2:ℤ) • i.val.1 at ht
  rw [hhj,ht,neg_smul,neg_neg]

instance system_reduced (h : Data D) : h.system.IsReduced := by
  constructor
  intro i j hij
  rw [← h.system.coxeterWeight_eq_four_iff_not_linearIndependent,RootPairing.coxeterWeight,
    h.system_pair,h.system_pair] at hij
  have he : h.lattice.pairing i j * h.lattice.pairing j i = 4 := by
    change pairing i.val.1 j.val.2 * pairing j.val.1 i.val.2 = 4
    exact_mod_cast hij
  rcases four he with h1|h2|h3|h4|h5|h6
  · left
    rw [(h.lattice.pairing_two_two_iff i j).mp h1]
  · right
    apply (h.system.pairing_neg_two_neg_two_iff i j).mp
    rw [h.system_pair,h.system_pair]
    change pairing i.val.1 j.val.2 = -2 ∧ pairing j.val.1 i.val.2 = -2 at h2
    exact_mod_cast h2
  · exact False.elim (h.impossible i j h3)
  · exact False.elim (h.impossible' i j h4)
  · exact False.elim (h.impossible j i h5.symm)
  · exact False.elim (h.impossible' j i h6.symm)

def base (h : Data D) : h.system.Base := Classical.choice h.system.nonempty_base

end Data
end
end MinWeights

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Module
variable {r : ℕ} {D E : Finset (Xr r × Xr r)} {p q : Xr r × Xr r}

def Closed (D : Finset (Xr r × Xr r)) (U : Xr r × Xr r → Prop) : Prop :=
  ∀ p ∈ D, U p → ∀ q ∈ D, pairing p.1 q.2 ≠ 0 → U q

def part (D : Finset (Xr r × Xr r)) (p : Xr r × Xr r) : Finset (Xr r × Xr r) := by
  classical
  exact D.filter fun q => ∀ U, Closed D U → U p → U q

theorem mem_part : q ∈ part D p ↔ q ∈ D ∧ ∀ U, Closed D U → U p → U q := by
  classical
  exact Finset.mem_filter

theorem part_self (hp : p ∈ D) : p ∈ part D p :=
  mem_part.mpr ⟨hp,fun _ _ h => h⟩

theorem part_sub : part D p ⊆ D := fun _ h => (mem_part.mp h).1

theorem part_closed : Closed D (· ∈ part D p) := by
  intro q hq hq' x hx hn
  refine mem_part.mpr ⟨hx,?_⟩
  intro U hU hu
  exact hU q hq ((mem_part.mp hq').2 U hU hu) x hx hn

theorem within (hp : p ∈ D) (U : Xr r × Xr r → Prop) (hc : Closed (part D p) U)
    (hu : U p) (hq : q ∈ part D p) : U q := by
  have h := (mem_part.mp hq).2 (fun x => x ∈ part D p ∧ U x) (by
    intro a ha h1 b hb h2
    have ht := part_closed a ha h1.1 b hb h2
    exact ⟨ht,hc _ h1.1 h1.2 _ ht h2⟩) ⟨part_self hp,hu⟩
  exact h.2

variable (h : Data D)
include h in
theorem pairing_zero (hp : p ∈ D) (hq : q ∈ D) :
    pairing p.1 q.2 = 0 ↔ pairing q.1 p.2 = 0 :=
  h.lattice.pairing_eq_zero_iff' (i:=⟨p,hp⟩) (j:=⟨q,hq⟩)

include h in
theorem part_symm (_hp : p ∈ D) (hq : q ∈ part D p) : p ∈ part D q := by
  by_contra hn
  have he := (mem_part.mp hq).2 (fun x => x ∉ part D q) (by
    intro x hx hn y hy hne hmem
    exact hn (part_closed y hy hmem x hx (mt (h.pairing_zero hy hx).mp hne))) hn
  exact he (part_self (part_sub hq))

include h in
theorem part_eq (hp : p ∈ D) (hq : q ∈ part D p) : part D p = part D q := by
  ext x
  exact ⟨fun hx => (mem_part.mp hx).2 _ part_closed (h.part_symm hp hq),
    fun hx => (mem_part.mp hx).2 _ part_closed hq⟩

include h in
theorem saturated (hs : E ⊆ D) (hc : Closed D (· ∈ E)) : Data E where
  pair p hp := h.pair p (hs hp)
  inj p hp q hq := h.inj p (hs hp) q (hs hq)
  red p hp q hq := h.red p (hs hp) q (hs hq)
  refl p hp q hq := by
    have h1 := h.refl _ (hs hp) _ (hs hq)
    by_cases he : pairing q.1 p.2 = 0
    · have he' := (h.pairing_zero (hs hq) (hs hp)).mp he
      rw [pairing_comm p.1 q.2] at he'
      simpa [reflWeight,he,he'] using hq
    · apply hc _ (hs hp) hp _ h1
      apply mt (h.pairing_zero (hs hp) h1).mp
      change pairing (reflWeight p.1 p.2 q.1) p.2 ≠ 0
      rw [reflWeight,pair_sub_mul,h.pair p (hs hp)]
      omega

theorem on_part (h : Data D) (p : Xr r × Xr r) : Data (part D p) :=
  h.saturated part_sub part_closed

include h in
theorem orthogonal (hp : p ∈ D) (hq : q ∈ D) (hne : part D p ≠ part D q) :
    pairing p.1 q.2 = 0 := by
  by_contra hw
  exact hne (h.part_eq hp (part_closed p hp (part_self hp) q hq hw))

def pieces (D : Finset (Xr r × Xr r)) := D.image (part D)

theorem cover : (pieces D).biUnion id = D := by
  ext p
  constructor
  · intro hp
    obtain ⟨E,hE,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hE
    exact part_sub hp
  · intro hp
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨p,hp,rfl⟩,part_self hp⟩

include h in
theorem minimal (hp : p ∈ D) (U : Xr r × Xr r → Prop) (hc : Closed (part D p) U)
    (hq : q ∈ part D p) (hu : U q) : ∀ x ∈ part D p, U x := by
  rw [h.part_eq hp hq] at hc ⊢
  exact fun _ => within (part_sub hq) U hc hu

def Atom (D : Finset (Xr r × Xr r)) : Prop :=
  D.Nonempty ∧ ∀ U, Closed D U → ∀ p ∈ D, U p → ∀ q ∈ D, U q

include h in
theorem partition (hE : E ∈ pieces D) : Data E ∧ Atom E := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hE
  exact ⟨h.on_part p,⟨p,part_self hp⟩,fun U hc _ hq hu => h.minimal hp U hc hq hu⟩

theorem irreducible (h : Data D) (ha : Atom D) : h.system.IsIrreducible := by
  classical
  obtain ⟨p,hp⟩ := ha.1
  have : Nontrivial (V D) := ⟨_,_,h.system.ne_zero ⟨p,hp⟩⟩
  apply RootPairing.IsIrreducible.mk'
  intro M hs hm
  let L : h.system.invtRootSubmodule := ⟨M,h.system.mem_invtRootSubmodule_iff.mpr hs⟩
  have hn : L ≠ ⊥ := fun he => hm (congrArg Subtype.val he)
  rw [ne_eq,RootPairing.invtRootSubmodule.eq_bot_iff L] at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let U : Xr r × Xr r → Prop := fun x => ∃ hx : x ∈ D, h.system.root ⟨x,hx⟩ ∈ M
  have hc : Closed D U := by
    intro x hx hxx y hy hne
    obtain ⟨_,hxm⟩ := hxx
    refine ⟨hy,?_⟩
    by_contra hy'
    have ht := LinearMap.mem_ker.mp (RootPairing.invtRootSubmodule.le_ker_coroot' L hy' hxm)
    change h.system.pairing ⟨x,hx⟩ ⟨y,hy⟩ = 0 at ht
    rw [h.system_pair] at ht
    exact hne (by exact_mod_cast ht)
  suffices L = ⊤ from congrArg Subtype.val this
  apply (RootPairing.invtRootSubmodule.eq_top_iff L).mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨_,hj⟩ := ha.2 U hc i.val i.property ⟨i.property,hi⟩ j.val j.property
  exact hj

open RootPairing.GeckConstruction in
theorem commutator (h : Data D) (ha : Atom D) (B : h.system.Base) {i j : B.support} (hne : i ≠ j) :
    e i * f j = f j * e i := by
  have := h.irreducible ha
  exact sub_eq_zero.mp (lie_e_f_ne hne)

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open RootPairing.GeckConstruction
open scoped Classical
variable {r : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable (R : Type) [CommRing R]

abbrev Idx (B : d.system.Base) := ↥B.support ⊕ ↥D

def Gweight (B : d.system.Base) : Idx B → Xr r := Sum.elim 0 (fun p => p.val.1)

def posZ (i : B.support) : Matrix (Idx B) (Idx B) ℤ := (e i).map Rat.num
def negZ (i : B.support) : Matrix (Idx B) (Idx B) ℤ := (f i).map Rat.num
def Gpos (i : B.support) : Matrix (Idx B) (Idx B) R := (Int.castRingHom R).mapMatrix (posZ i)
def Gneg (i : B.support) : Matrix (Idx B) (Idx B) R := (Int.castRingHom R).mapMatrix (negZ i)

def diagZ (i : B.support) : Matrix (Idx B) (Idx B) ℤ :=
  Matrix.diagonal (fun p => pairing (Gweight B p) i.val.val.2)

theorem num_succ (z : ℕ) : (((z:ℚ) + 1).num : ℚ) = z + 1 := by
  rw [← Nat.cast_add_one,Rat.num_natCast,Int.cast_natCast]

theorem posQ (i : B.support) : (Int.castRingHom ℚ).mapMatrix (posZ i) = e i := by
  classical
  let := d.system.indexNeg
  ext (x|x) (y|y) <;> simp [posZ,e,apply_ite,num_succ] <;> split <;> tauto

theorem negQ (i : B.support) : (Int.castRingHom ℚ).mapMatrix (negZ i) = f i := by
  classical
  let := d.system.indexNeg
  ext (x|x) (y|y) <;> simp [negZ,f,apply_ite,num_succ] <;> split <;> tauto

theorem diagQ (i : B.support) : (Int.castRingHom ℚ).mapMatrix (diagZ i) = h i := by
  classical
  rw [h_eq_diagonal]
  have he (p : ↥D) : (d.system.pairingIn ℤ p i : ℚ) = (pairing p.val.1 i.val.val.2 : ℚ) := by
    rw [← d.system_pair]
    exact d.system.algebraMap_pairingIn ℤ _ _
  ext (x|x) (y|y) <;> simp [diagZ,Gweight,Matrix.diagonal_apply,apply_ite,he,show ∀ b : Xr r, pairing 0 b = 0 from fun b => by simp [pairing]]
  split <;> tauto

theorem cast_inj {n : Type} [Fintype n] [DecidableEq n] :
    Function.Injective ((Int.castRingHom ℚ).mapMatrix : Matrix n n ℤ →+* _) := by
  intro A B h
  ext x y
  exact Int.cast_injective (α:=ℚ) (congrArg (fun M : Matrix n n ℚ => M x y) h)

theorem Gcommute (ha : Atom D) {i j : B.support} (hne : i ≠ j) :
    Commute (Gpos R i) (Gneg R j) := by
  have hh : posZ i * negZ j = negZ j * posZ i := by
    apply cast_inj
    rw [map_mul,map_mul,posQ,negQ]
    exact d.commutator ha B hne
  exact (show Commute (posZ i) (negZ j) from hh).map (Int.castRingHom R).mapMatrix

theorem Gbracket (i : B.support) : Gpos R i * Gneg R i - Gneg R i * Gpos R i =
    Matrix.diagonal (fun p => (pairing (Gweight B p) i.val.val.2 : R)) := by
  have hh : posZ i * negZ i - negZ i * posZ i = diagZ i := by
    apply cast_inj
    rw [map_sub,map_mul,map_mul,posQ,negQ,diagQ]
    exact lie_e_f_same i
  unfold Gpos Gneg
  rw [← map_mul,← map_mul,← map_sub,hh]
  ext x y
  simp [diagZ,Matrix.diagonal_apply,apply_ite]
  split <;> tauto

theorem Gpos_ne [Nontrivial R] (i : B.support) : Gpos R i ≠ 0 := by
  classical
  let := d.system.indexNeg
  intro hh
  have ht := congrArg (fun M : Matrix (Idx B) (Idx B) R => M (.inl i) (.inr (-i.val))) hh
  simp [Gpos,posZ,e] at ht

theorem Gneg_ne [Nontrivial R] (i : B.support) : Gneg R i ≠ 0 := by
  classical
  intro hh
  have ht := congrArg (fun M : Matrix (Idx B) (Idx B) R => M (.inl i) (.inr i.val)) hh
  simp [Gneg,negZ,f] at ht

def Qweight (B : d.system.Base) : Idx B → V D := Sum.elim 0 d.system.root

theorem weight_equivalence (B : d.system.Base) (x : Idx B) :
    (Qweight B x).val = rat (Gweight B x) := by
  cases x
  · funext i
    change (0:ℚ) = ((0:ℤ):ℚ)
    simp
  · rfl

theorem pos_support (i : B.support) (x y : Idx B) (hne : e i x y ≠ 0) :
    Qweight B x - Qweight B y = d.system.root i := by
  let := d.system.indexNeg
  cases x with
  | inl k =>
    cases y with
    | inl j => simp [e] at hne
    | inr j =>
      have he : j = -i.val := by
        simp [e] at hne
        exact hne.2
      rw [he]
      change 0 - d.system.root (-i.val) = _
      simp
  | inr k =>
    cases y with
    | inl j =>
      have he : k = i.val := by
        by_contra he
        simp [e,he] at hne
      rw [he]
      exact sub_zero _
    | inr j =>
      have he : d.system.root k = d.system.root i + d.system.root j := by
        by_contra he
        simp [e,he] at hne
      exact sub_eq_iff_eq_add.mpr he

theorem neg_support (i : B.support) (x y : Idx B) (hne : f i x y ≠ 0) :
    Qweight B x - Qweight B y = -d.system.root i := by
  let := d.system.indexNeg
  cases x with
  | inl k =>
    cases y with
    | inl j => simp [f] at hne
    | inr j =>
      have he : j = i.val := by
        by_contra he
        simp [f,he] at hne
      rw [he]
      exact zero_sub _
  | inr k =>
    cases y with
    | inl j =>
      have he : k = -i.val := by
        simp [f] at hne
        exact hne.1
      rw [he]
      change d.system.root (-i.val) - 0 = _
      simp
    | inr j =>
      have he : d.system.root k = d.system.root j - d.system.root i := by
        by_contra he
        simp [f,he] at hne
      change d.system.root k - d.system.root j = _
      rw [he]
      abel

theorem Gpos_support (i : B.support) (x y : Idx B) (hne : Gpos R i x y ≠ 0) :
    Gweight B x - Gweight B y = i.val.val.1 := by
  have he := congrArg Subtype.val (pos_support i x y (by
    intro hz
    simp [Gpos,posZ,hz] at hne))
  change (Qweight B x).val - (Qweight B y).val = rat i.val.val.1 at he
  rw [weight_equivalence,weight_equivalence] at he
  apply rat_inj
  rw [← he]
  funext j
  simp [rat]

theorem Gneg_support (i : B.support) (x y : Idx B) (hne : Gneg R i x y ≠ 0) :
    Gweight B x - Gweight B y = -i.val.val.1 := by
  have he := congrArg Subtype.val (neg_support i x y (by
    intro hz
    simp [Gneg,negZ,hz] at hne))
  change (Qweight B x).val - (Qweight B y).val = -rat i.val.val.1 at he
  rw [weight_equivalence,weight_equivalence] at he
  apply rat_inj
  funext j
  have hh := congrFun he j
  simpa [rat] using hh

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open RootPairing.GeckConstruction
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ}

structure Ladder (A : Matrix I I ℤ) (l : I → ℕ) (U : I → Prop) : Prop where
  bound : ∀ x, l x ≤ 3
  incoming : ∀ x y, A x y ≠ 0 → U x
  rise : ∀ x y, A x y ≠ 0 → U y → l x = l y + 1 ∧ (l x : ℤ) ∣ A x y
  stop : ∀ x y, A x y ≠ 0 → ¬ U y → ∀ z, A z x = 0

def Divided (A : Matrix I I ℤ) : Prop :=
  A ^ 4 = 0 ∧ ∀ n : ℕ, ∀ x y : I, (n.factorial : ℤ) ∣ (A ^ n) x y

namespace Ladder
variable {l : I → ℕ} {U : I → Prop} (h : Ladder A l U)

include h in
theorem terminal {y : I} (hy : ¬ U y) (n : ℕ) (x : I) : (A ^ (n+2)) x y = 0 := by
  have hs (z : I) : (A ^ 2) z y = 0 := by
    rw [sq,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases he : A w y = 0
    · rw [he,mul_zero]
    · rw [h.stop w y he hy z,zero_mul]
  rw [pow_add,Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun z _ => by rw [hs,mul_zero])

include h in
theorem down {y : I} (hy : U y) (n : ℕ) (x : I) :
    (((l x).descFactorial n : ℕ) : ℤ) ∣ (A ^ n) x y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.dvd_sum
    intro z _
    by_cases hz : A x z = 0
    · rw [hz,zero_mul]; exact dvd_zero _
    by_cases hw : U z
    · obtain ⟨h1,h2⟩ := h.rise _ _ hz hw
      have h3 := ih z
      rw [h1,Nat.succ_descFactorial_succ,Nat.cast_mul]
      rw [h1] at h2
      exact mul_dvd_mul h2 h3
    · have ht : (A ^ n) z y = 0 := by
        cases n with
        | zero =>
          have hne : z ≠ y := fun he => hw (he.symm ▸ hy)
          simp [Matrix.one_apply,hne]
        | succ n =>
          rw [pow_succ',Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro w _
          have hz' : A z w = 0 := by
            by_contra he
            exact hw (h.incoming z w he)
          rw [hz',zero_mul]
      rw [ht,mul_zero]; exact dvd_zero _

include h in
theorem divided : Divided A := by
  constructor
  · ext x y
    rw [Matrix.zero_apply]
    by_cases hy : U y
    · have h4 := h.down hy 4 x
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have := h.bound x;omega),
          Nat.cast_zero,zero_dvd_iff] at h4
      exact h4
    · exact h.terminal hy 2 x
  · intro n x y
    by_cases hy : U y
    · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_descFactorial (l x) n))
        (h.down hy n x)
    · match n with
      | 0 => simp
      | 1 => simp
      | n+2 => rw [h.terminal hy n x];exact dvd_zero _
end Ladder

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open RootPairing.GeckConstruction
open scoped Classical

variable {r : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}

def regular (i : B.support) : Idx B → Prop :=
  Sum.elim (fun j => j = i) (fun _ => True)

def level (i : B.support) : Idx B → ℕ :=
  Sum.elim (fun _ => 1) (fun j => if j = i.val then 2 else d.system.chainBotCoeff i j)

theorem pos_ne {i : B.support} {x y : Idx B} (hne : posZ i x y ≠ 0) : e i x y ≠ 0 := by
  intro hz
  simp [posZ,hz] at hne

theorem end_zero (i : B.support) (x : Idx B) : posZ i x (.inr i.val) = 0 := by
  by_contra hn
  have he := pos_support i _ _ (pos_ne hn)
  cases x with
  | inl j =>
    change 0 - d.system.root i = d.system.root i at he
    have he' : (2:ℚ) • d.system.root i = 0 := by rw [two_smul];linear_combination (norm := abel) -he
    exact d.system.ne_zero _ ((smul_eq_zero.mp he').resolve_left two_ne_zero)
  | inr j =>
    change d.system.root j - d.system.root i = d.system.root i at he
    have ht := d.system.linearIndependent_of_add_mem_range_root' (i:=i) (j:=i) ⟨j,sub_eq_iff_eq_add.mp he⟩
    exact (RootPairing.IsReduced.linearIndependent_iff d.system |>.mp ht).1 rfl

theorem pos_ladder (i : B.support) : Ladder (posZ i) (level i) (regular i) := by
  let := d.system.indexNeg
  constructor
  · rintro (x|x)
    · exact Nat.le_succ_of_le (by decide : 1 ≤ 2)
    · change (if x = i.val then 2 else d.system.chainBotCoeff i x) ≤ 3
      split
      · decide
      · have ht := RootPairing.chainBotCoeff_add_chainTopCoeff_le_three
          (P:=d.system) (i:=i.val) (j:=x)
        omega
  · rintro (x|x) (y|y) hxy
    · simp [posZ,e] at hxy
    · have h := pos_ne hxy
      simp [e] at h
      exact h.1
    · trivial
    · trivial
  · rintro (x|x) (y|y) hxy hy
    · simp [posZ,e] at hxy
    · have h := pos_ne hxy
      simp [e] at h
      obtain ⟨hx,hy'⟩ := h
      subst x
      subst y
      refine ⟨?_,one_dvd _⟩
      have h₀ : d.system.chainBotCoeff i.val (d.system.reflectionPerm i.val i.val) = 0 := by
        rw [RootPairing.chainBotCoeff_reflectionPerm_right]
        exact RootPairing.chainTopCoeff_of_not_linearIndependent
          (by rw [RootPairing.IsReduced.linearIndependent_iff];simp)
      have hn : d.system.reflectionPerm i.val i.val ≠ i.val := by
        intro he
        apply (show posZ i (.inl i) (.inr i.val) ≠ 0 from he ▸ hxy)
        exact end_zero i _
      simp [level,hn,h₀]
    · change y = i at hy
      subst y
      have h := pos_ne hxy
      simp [e] at h
      subst x
      simp [level,posZ,e]
    · have he : d.system.root x = d.system.root i + d.system.root y := by
        by_contra hn
        have hz := pos_ne hxy
        simp [e,hn] at hz
      have hxy' := d.system.linearIndependent_of_add_mem_range_root' (i:=i) (j:=y) ⟨x,he⟩
      have hy' : y ≠ i.val := (RootPairing.IsReduced.linearIndependent_iff d.system |>.mp hxy').1.symm
      have hx' : x ≠ i.val := by
        intro hh
        rw [hh] at he
        exact d.system.ne_zero _ (add_left_cancel (he.symm.trans (add_zero _).symm))
      have hstep := RootPairing.chainBotCoeff_of_add hxy' (k:=x) (he.trans (add_comm _ _))
      simp only [level,Sum.elim_inr,ite_eq_right hy',ite_eq_right hx',hstep]
      refine ⟨trivial,?_⟩
      change (((d.system.chainBotCoeff i y + 1:ℕ):ℤ)) ∣ (e i (.inr x) (.inr y)).num
      simp only [e,Matrix.fromBlocks_apply₂₂,Matrix.of_apply,ite_eq_left he]
      rw [← Nat.cast_add_one,Rat.num_natCast]
  · rintro (x|x) (y|y) hxy hy z
    · simp [posZ,e] at hxy
    · exact (hy trivial).elim
    · have h := pos_ne hxy
      simp [e] at h
      have hx := h.1
      subst x
      exact end_zero i _
    · exact (hy trivial).elim

theorem pos_divided (i : B.support) : Divided (posZ i) := (pos_ladder i).divided

def flipZ (B : d.system.Base) : Matrix (Idx B) (Idx B) ℤ := (ω B).map Rat.num

theorem flipQ (B : d.system.Base) : (Int.castRingHom ℚ).mapMatrix (flipZ B) = ω B := by
  let := d.system.indexNeg
  ext (x|x) (y|y) <;> simp [flipZ,ω,Matrix.one_apply,apply_ite]

theorem flip_sq (B : d.system.Base) : flipZ B * flipZ B = 1 := by
  apply cast_inj
  rw [map_mul,map_one,flipQ,ω_mul_ω]
  ext x y
  simp [Matrix.one_apply]

theorem intertwines (i : B.support) : flipZ B * posZ i = negZ i * flipZ B := by
  apply cast_inj
  rw [map_mul,map_mul,flipQ,posQ,negQ]
  exact ω_mul_e i

theorem lower_power (i : B.support) (n : ℕ) :
    negZ i ^ n = flipZ B * posZ i ^ n * flipZ B := by
  induction n with
  | zero => simp [flip_sq]
  | succ n ih =>
    rw [pow_succ',pow_succ',← mul_assoc,intertwines,ih]
    simp only [mul_assoc]

theorem neg_divided (i : B.support) : Divided (negZ i) := by
  constructor
  · rw [lower_power,(pos_divided i).1,mul_zero,zero_mul]
  · intro n x y
    rw [lower_power,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro z _
    apply dvd_mul_of_dvd_left
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro w _
    exact dvd_mul_of_dvd_right ((pos_divided i).2 n _ _) _


end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {A F : Matrix I I ℤ}

def dividedZ (A : Matrix I I ℤ) (n : ℕ) : Matrix I I ℤ :=
  Matrix.of (fun x y => (A ^ n) x y / (n.factorial:ℤ))

theorem fac_z (h : Divided A) (n : ℕ) : (n.factorial:ℤ) • dividedZ A n = A ^ n := by
  ext x y
  change (n.factorial:ℤ) * ((A ^ n) x y / (n.factorial:ℤ)) = _
  rw [mul_comm,Int.ediv_mul_cancel (h.2 n x y)]

theorem prodZ (h : Divided A) (n m : ℕ) :
    dividedZ A n * dividedZ A m = (((n+m).choose m:ℕ):ℤ) • dividedZ A (n+m) := by
  have h₁ : (n.factorial:ℤ) ≠ 0 := by positivity
  have h₂ : (m.factorial:ℤ) ≠ 0 := by positivity
  apply smul_right_injective (Matrix I I ℤ) (mul_ne_zero h₁ h₂)
  dsimp only
  rw [mul_smul,← mul_smul_comm,← smul_mul_assoc,fac_z h,fac_z h,← pow_add,← mul_smul]
  have hf : (n.factorial:ℤ) * (m.factorial:ℤ) * (((n+m).choose m:ℕ):ℤ) = ((n+m).factorial:ℤ) := by
    rw [mul_comm,← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n m
  rw [hf,fac_z h]

theorem vanishZ (h : Divided A) {n : ℕ} (hn : 4 ≤ n) : dividedZ A n = 0 := by
  apply smul_right_injective (Matrix I I ℤ) (show (n.factorial:ℤ) ≠ 0 by positivity)
  dsimp only
  rw [fac_z h,smul_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,h.1,zero_mul]

variable (R : Type) [CommRing R]

def divTerm (R : Type) [CommRing R] (A : Matrix I I ℤ) (n : ℕ) :=
  (Int.castRingHom R).mapMatrix (dividedZ A n)

theorem divTerm_zero (A : Matrix I I ℤ) : divTerm R A 0 = 1 := by
  have hh : dividedZ A 0 = 1 := by ext; simp [dividedZ]
  unfold divTerm
  rw [hh,map_one]

theorem divTerm_one (A : Matrix I I ℤ) : divTerm R A 1 = (Int.castRingHom R).mapMatrix A := by
  have hh : dividedZ A 1 = A := by ext; simp [dividedZ]
  rw [divTerm,hh]

theorem divTerm_vanish (h : Divided A) (n : ℕ) (hn : 4 ≤ n) : divTerm R A n = 0 := by
  rw [divTerm,vanishZ h hn,map_zero]

theorem divTerm_mul (h : Divided A) (n m : ℕ) :
    divTerm R A n * divTerm R A m =
      (((n+m).choose m:ℕ):R) • divTerm R A (n+m) := by
  unfold divTerm
  rw [← map_mul,prodZ h,map_zsmul,← Int.cast_smul_eq_zsmul R,Int.cast_natCast]

def curve (R : Type) [CommRing R] (A : Matrix I I ℤ) (z : R) : Matrix I I R :=
  1 + z • divTerm R A 1 + z^2 • divTerm R A 2 + z^3 • divTerm R A 3

def weyl (R : Type) [CommRing R] (A F : Matrix I I ℤ) : Matrix I I R :=
  curve R A 1 * curve R F (-1) * curve R A 1

theorem curve_zero (A : Matrix I I ℤ) : curve R A 0 = 1 := by simp [curve]

theorem curve_add (h : Divided A) (z w : R) :
    curve R A (z+w) = curve R A z * curve R A w := by
  have h4 := divTerm_vanish R h 4 (by decide)
  have h5 := divTerm_vanish R h 5 (by decide)
  have h6 := divTerm_vanish R h 6 (by decide)
  simp only [curve,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    divTerm_mul R h,Nat.reduceAdd,h4,h5,h6,smul_zero,add_zero,smul_smul]
  norm_num [Nat.choose]
  module

theorem curve_mul_neg (h : Divided A) (z : R) :
    curve R A z * curve R A (-z) = 1 := by
  rw [← curve_add R h,add_neg_cancel,curve_zero]

def curveUnit (A : Matrix I I ℤ) (h : Divided A) (z : R) : (Matrix I I R)ˣ :=
  ⟨curve R A z,curve R A (-z),curve_mul_neg R h z,by rw [← curve_add R h,neg_add_cancel,curve_zero]⟩

end
end MinWeights.Data

namespace MinWeights
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {r : ℕ} {W : Finset (Xr r)} {a b c d : Xr r}

structure RootString (W : Finset (Xr r)) (a b : Xr r) : Prop where
  pair : pairing a b = 2
  bound : ∀ x ∈ W, -1 ≤ pairing x b ∧ pairing x b ≤ 1
  reflect : ∀ x ∈ W, reflWeight a b x ∈ W

theorem pairing_neg (x y : Xr r) : pairing (-x) y = -pairing x y := (height y).map_neg x

theorem pairing_neg' (x y : Xr r) : pairing x (-y) = -pairing x y := by
  rw [pairing_comm x, pairing_neg,pairing_comm y]

theorem RootString.neg (h : RootString W a b) : RootString W (-a) (-b) where
  pair := by rw [pairing_neg,pairing_neg',neg_neg,h.pair]
  bound x hx := by
    rw [pairing_neg']
    have := h.bound x hx
    omega
  reflect x hx := by
    simpa only [reflWeight,pairing_neg',neg_smul,smul_neg,neg_neg] using h.reflect x hx

theorem RootString.step (h : RootString W a b) (x : ↥W) :
    x.val + a ∈ W ↔ pairing x.val b = -1 := by
  constructor
  · intro hm
    have h1 := h.bound _ hm
    have h2 := h.bound _ x.property
    rw [pair_add,h.pair] at h1
    omega
  · intro he
    simpa [reflWeight,he] using h.reflect _ x.property

variable (R : Type) [CommRing R]

def stepMatrix (W : Finset (Xr r)) (a : Xr r) : Matrix ↥W ↥W R :=
  Matrix.of (fun x y => if x.val = y.val + a then 1 else 0)

theorem step_apply (x y : ↥W) : stepMatrix R W a x y =
    if x.val = y.val + a then 1 else 0 := rfl

theorem step_weight (x y : ↥W) (h : stepMatrix R W a x y ≠ 0) : x.val - y.val = a := by
  rw [step_apply] at h
  split at h
  · rename_i hxy
    rw [hxy]; abel
  · contradiction

theorem step_product (x y : ↥W) : (stepMatrix R W a * stepMatrix R W c) x y =
    if y.val + c ∈ W ∧ x.val = y.val + c + a then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hm : y.val + c ∈ W
  · let z : ↥W := ⟨y.val+c,hm⟩
    rw [Finset.sum_eq_single z]
    · simp [step_apply,z,hm]
    · intro w _ hw
      have hne : w.val ≠ y.val + c := fun he => hw (Subtype.ext he)
      simp [step_apply,hne]
    · simp
  · rw [ite_eq_right (fun h => hm h.1)]
    apply Finset.sum_eq_zero
    intro w _
    have hne : w.val ≠ y.val + c := fun he => hm (he ▸ w.property)
    simp [step_apply,hne]

theorem step_sq (h : RootString W a b) : stepMatrix R W a ^ 2 = 0 := by
  ext x y
  rw [sq,step_product,Matrix.zero_apply]
  apply ite_eq_right
  rintro ⟨_,he⟩
  have h1 := h.bound _ x.property
  have h2 := h.bound _ y.property
  rw [he,pair_add,pair_add,h.pair] at h1
  omega

theorem step_commute (h : RootString W a b) (g : RootString W c d)
    (hcb : 0 ≤ pairing c b) (had : 0 ≤ pairing a d) :
    Commute (stepMatrix R W a) (stepMatrix R W c) := by
  change _ * _ = _ * _
  ext x y
  rw [step_product,step_product,add_right_comm y.val a c]
  by_cases he : x.val = y.val + c + a
  · have h1 := h.bound _ x.property
    have h2 := h.bound _ y.property
    have h3 := g.bound _ x.property
    have h4 := g.bound _ y.property
    rw [he,pair_add,pair_add,h.pair] at h1
    rw [he,pair_add,pair_add,g.pair] at h3
    have ha := (h.step y).mpr (by omega)
    have hc := (g.step y).mpr (by omega)
    rw [ite_eq_left ⟨hc,he⟩,ite_eq_left ⟨ha,he⟩]
  · simp [he]

theorem step_diag (h : RootString W a b) : stepMatrix R W (-a) * stepMatrix R W a =
    Matrix.diagonal fun y : ↥W => if pairing y.val b = -1 then (1:R) else 0 := by
  ext x y
  simp only [step_product,Matrix.diagonal_apply,h.step y,add_neg_cancel_right]
  by_cases he : x = y
  · simp [he]
  · have ht : x.val ≠ y.val := fun eq => he (Subtype.ext eq)
    simp [ht,he]

theorem step_diag' (h : RootString W a b) : stepMatrix R W a * stepMatrix R W (-a) =
    Matrix.diagonal fun y : ↥W => if pairing y.val b = 1 then (1:R) else 0 := by
  simpa only [neg_neg,pairing_neg',neg_inj] using step_diag R h.neg

theorem step_bracket (h : RootString W a b) :
    stepMatrix R W a * stepMatrix R W (-a) - stepMatrix R W (-a) * stepMatrix R W a =
      Matrix.diagonal fun y : ↥W => (pairing y.val b : R) := by
  rw [step_diag R h,step_diag' R h,Matrix.diagonal_sub]
  congr 1
  funext y
  have hb := h.bound _ y.property
  change (if pairing y.val b = 1 then (1:R) else 0) -
    (if pairing y.val b = -1 then (1:R) else 0) = _
  have hc : pairing y.val b = -1 ∨ pairing y.val b = 0 ∨ pairing y.val b = 1 := by omega
  rcases hc with he|he|he <;> simp [he]

theorem simple_commute (h : RootString W a b) (g : RootString W c d)
    (hcb : pairing c b ≤ 0) (had : pairing a d ≤ 0) :
    Commute (stepMatrix R W a) (stepMatrix R W (-c)) :=
  step_commute R h g.neg (by rw [pairing_neg];omega) (by rw [pairing_neg'];omega)

def expStep (W : Finset (Xr r)) (a : Xr r) (z : R) : Matrix ↥W ↥W R :=
  1 + z • stepMatrix R W a

theorem expStep_add (h : RootString W a b) (z t : R) :
    expStep R W a (z+t) = expStep R W a z * expStep R W a t := by
  unfold expStep
  have hs := step_sq R h
  rw [sq] at hs
  simp only [add_smul,add_mul,mul_add,smul_mul_assoc,one_mul,mul_smul_comm,hs,smul_zero,mul_one]
  abel


theorem step_triple (h : RootString W a b) :
    stepMatrix R W a * stepMatrix R W (-a) * stepMatrix R W a = stepMatrix R W a := by
  rw [mul_assoc,step_diag R h]
  ext x y
  rw [Matrix.mul_diagonal,step_apply]
  by_cases he : x.val = y.val + a
  · have hs := (h.step y).mp (he ▸ x.property)
    rw [ite_eq_left hs,mul_one]
  · simp [he]

def weylStep (W : Finset (Xr r)) (a : Xr r) : Matrix ↥W ↥W R :=
  expStep R W a 1 * expStep R W (-a) (-1) * expStep R W a 1

theorem weyl_formula (h : RootString W a b) :
    weylStep R W a = 1 + stepMatrix R W a - stepMatrix R W (-a) -
      stepMatrix R W a * stepMatrix R W (-a) - stepMatrix R W (-a) * stepMatrix R W a := by
  have hs := step_sq R h
  rw [sq] at hs
  simp only [weylStep,expStep,one_smul,neg_smul,add_mul,mul_add,one_mul,mul_one,
    mul_neg,neg_mul,hs,step_triple R h]
  abel

theorem weyl_weight (h : RootString W a b) (x y : ↥W) (hne : weylStep R W a x y ≠ 0) :
    x.val = reflWeight a b y.val := by
  rw [weyl_formula R h,step_diag R h,step_diag' R h] at hne
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_apply,Matrix.one_apply,step_apply] at hne
  by_cases ha : x.val = y.val + a
  · have hs := (h.step y).mp (ha ▸ x.property)
    simpa [reflWeight,hs] using ha
  by_cases hb : x.val = y.val + -a
  · have hs := (h.neg.step y).mp (hb ▸ x.property)
    rw [pairing_neg',neg_inj] at hs
    simpa [reflWeight,hs,sub_eq_add_neg] using hb
  by_cases he : x = y
  · subst x
    have hm : pairing y.val b ≠ -1 := fun hy => by simp [ha,hb,hy] at hne
    have hp : pairing y.val b ≠ 1 := fun hy => by simp [ha,hb,hy] at hne
    have hz : pairing y.val b = 0 := by have := h.bound _ y.property; omega
    simp [reflWeight,hz]
  · simp [ha,hb,he] at hne

theorem generators {D : Finset (Xr r × Xr r)}
    (hd : ∀ p ∈ D, pairing p.1 p.2 = 2)
    (hc : ∀ p ∈ D, ∀ q ∈ D, (reflWeight p.1 p.2 q.1, reflWeight p.2 p.1 q.2) ∈ D) :
    ∃ W : Finset (Xr r), (∀ p ∈ D, RootString W p.1 p.2) ∧
      (∀ x : Xr r, x ∈ Submodule.span ℤ (↑(W ∪ D.image Prod.fst) : Set (Xr r))) := by
  obtain ⟨W,hb,hs,hg⟩ := witnesses hd hc
  exact ⟨W,fun p hp => ⟨hd p hp,fun x hx => hb x hx p hp,fun x hx => hs x hx p hp⟩,hg⟩

theorem adjoint_nonvanishing [Nontrivial R] (hab : pairing a b = 2) :
    (∃ i, (a i : R) ≠ 0) ∨ (∃ i, (b i : R) ≠ 0) := by
  by_contra! h
  have h2 := congrArg (Int.cast : ℤ → R) hab.symm
  simp only [pairing,Int.cast_sum,Int.cast_mul,h.1,zero_mul,Finset.sum_const_zero] at h2
  haveI : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa only [Int.cast_ofNat,Nat.cast_ofNat] using h2)
  have h4 : (4:ℤ) ∣ pairing a b := by
    apply Finset.dvd_sum
    intro i _
    have ha := (CharP.intCast_eq_zero_iff R 2 _).mp (h.1 i)
    have hb := (CharP.intCast_eq_zero_iff R 2 _).mp (h.2 i)
    exact mul_dvd_mul ha hb
  rw [hab] at h4
  exact (by decide : ¬ (4:ℤ) ∣ 2) h4

end
end MinWeights

namespace MinWeights.Data
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A F H T : Matrix I I ℤ}

def six (A : Matrix I I ℤ) := 6 + 6 * A + 3 * A ^ 2 + A ^ 3

theorem divTerm_int (A : Matrix I I ℤ) (n : ℕ) : divTerm ℤ A n = dividedZ A n := by
  ext x y
  simp [divTerm]

theorem six_curve (h : Divided A) :
    (6 : ℤ) • curve ℤ A 1 = six A ∧ (6 : ℤ) • curve ℤ A (-1) = six (-A) := by
  have h1 : dividedZ A 1 = A := by ext; simp [dividedZ]
  have h2 : (6:ℤ) • dividedZ A 2 = 3 * A ^ 2 := by
    rw [show (6:ℤ) = 3 * (Nat.factorial 2:ℤ) by decide,mul_smul,fac_z h]
    norm_num [zsmul_eq_mul]
  have h3 : (6:ℤ) • dividedZ A 3 = A ^ 3 := fac_z h 3
  simp only [curve,divTerm_int,h1,one_smul,one_pow,neg_one_smul,smul_add,h2,h3,
    show (-1:ℤ)^2 = 1 by decide,show (-1:ℤ)^3 = -1 by decide,smul_neg]
  norm_num [six,zsmul_eq_mul]
  noncomm_ring

structure AdStep (A F H T : Matrix I I ℤ) : Prop where
  first : T * A = A * T
  third : T * H = (H - 2*A) * T
  second : T * F = (F + H - A) * T

set_option maxHeartbeats 1200000 in
theorem adjoint_step (h4 : A ^ 4 = 0) (ht : (6:ℤ) • T = six A)
    (ha : A * H = H * A - 2 * A) (hf : A * F = F * A + H) : AdStep A F H T := by
  have h₂ : A^2 * H = H * A^2 - 4 * A^2 := by
    rw [sq A,mul_assoc,ha,mul_sub,← mul_assoc A H,ha]
    noncomm_ring
  have h₃ : A^3 * H = H * A^3 - 6 * A^3 := by
    rw [pow_succ' A 2,mul_assoc,h₂,mul_sub,← mul_assoc A H,ha]
    noncomm_ring
  have f₂ : A^2 * F = F * A^2 + 2 * H * A - 2 * A := by
    rw [sq A,mul_assoc,hf,mul_add,← mul_assoc A F,hf,ha]
    noncomm_ring
  have f₃ : A^3 * F = F * A^3 + 3 * H * A^2 - 6 * A^2 := by
    rw [pow_succ' A 2,mul_assoc,f₂,mul_sub,mul_add,← mul_assoc A F,hf]
    linear_combination (norm := noncomm_ring) 2 * ha * A
  have f₄ : A^4 * F = F * A^4 + 4 * H * A^3 - 12 * A^3 := by
    rw [pow_succ' A 3,mul_assoc,f₃,mul_sub,mul_add,← mul_assoc A F,hf]
    linear_combination (norm := noncomm_ring) 3 * ha * A^2
  rw [h4,zero_mul,mul_zero,zero_add] at f₄
  have hx : H * A^3 = 3 * A^3 := by
    apply smul_right_injective (Matrix I I ℤ) (show (4:ℤ) ≠ 0 by decide)
    dsimp only
    norm_num [zsmul_eq_mul]
    linear_combination (norm := noncomm_ring) -f₄
  constructor <;> apply smul_right_injective (Matrix I I ℤ) (show (6:ℤ) ≠ 0 by decide) <;>
    dsimp only <;> rw [← smul_mul_assoc,← mul_smul_comm,ht,six]
  · noncomm_ring
  · rw [add_mul,add_mul,add_mul,mul_assoc 6 A H,mul_assoc 3 (A^2) H,ha,h₂,h₃]
    linear_combination (norm := noncomm_ring) 2 * h4
  · rw [add_mul,add_mul,add_mul,mul_assoc 6 A F,mul_assoc 3 (A^2) F,hf,f₂,f₃]
    linear_combination (norm := noncomm_ring) h4 - hx

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {I : Type} [Fintype I] [DecidableEq I] {A F : Matrix I I ℤ}
variable {r : ℕ} {a b : Xr r} {w : I → Xr r}

def support (w : I → Xr r) (a : Xr r) (A : Matrix I I ℤ) : Prop :=
  ∀ x y : I, A x y ≠ 0 → w x - w y = a

def cartan (w : I → Xr r) (b : Xr r) : Matrix I I ℤ :=
  Matrix.diagonal fun x => pairing (w x) b

structure Simple (w : I → Xr r) (a b : Xr r) (A F : Matrix I I ℤ) : Prop where
  pair : pairing a b = 2
  pos : Divided A
  neg : Divided F
  plus : support w a A
  minus : support w (-a) F
  bracket : A*F - F*A = cartan w b

omit [DecidableEq I] in
theorem support_prod (h : support w a A) (g : support w b F) : support w (a+b) (A*F) := by
  intro x y hxy
  rw [Matrix.mul_apply] at hxy
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
  rw [← h x z hx,← g z y hy]
  abel

theorem support_pow (h : support w a A) (n : ℕ) : support w (n • a) (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    intro x y hxy
    by_cases he : x = y
    · rw [he,sub_self]
    · simp [he] at hxy
  | succ n ih =>
    rw [pow_succ,add_smul,one_smul]
    exact support_prod ih h

theorem support_term (R : Type) [CommRing R] (h : support w a A) (n : ℕ) (x y : I)
    (hne : divTerm R A n x y ≠ 0) : w x - w y = (n:ℤ) • a := by
  rw [natCast_zsmul]
  apply support_pow h n x y
  intro hz
  simp [divTerm,dividedZ,hz] at hne

theorem support_cartan (h : support w a A) (b : Xr r) :
    cartan w b * A - A * cartan w b = pairing a b • A := by
  ext x y
  simp only [cartan,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply]
  by_cases hz : A x y = 0
  · simp [hz]
  · rw [← h _ _ hz]
    have e : pairing (w x - w y) b = pairing (w x) b - pairing (w y) b :=
      (height b).map_sub _ _
    rw [e,smul_eq_mul]
    ring


theorem weyl_aux {H U V : Matrix I I ℤ} (ha : AdStep A F H U) (hf : AdStep (-F) (-A) (-H) V) :
    (U*V*U)*A = -F*(U*V*U) ∧ (U*V*U)*H = -H*(U*V*U) := by
  have h1 : V * A = (A + H - F) * V := by
    linear_combination (norm := noncomm_ring) -hf.second
  have h2 : V * H = (H - 2*F) * V := by
    linear_combination (norm := noncomm_ring) -hf.third
  have h3 : U * (A + H - F) = -F * U := by
    rw [mul_sub,mul_add,ha.first,ha.third,ha.second]
    noncomm_ring
  have h4 : V * (H-2*A) = (-H-2*A) * V := by
    rw [mul_sub,show V*(2*A) = 2*(V*A) by noncomm_ring,h1,h2]
    noncomm_ring
  have h5 : U * (-H-2*A) = -H * U := by
    rw [mul_sub,mul_neg,show U*(2*A) = 2*(U*A) by noncomm_ring,ha.first,ha.third]
    noncomm_ring
  constructor
  · rw [mul_assoc (U*V),ha.first,← mul_assoc,mul_assoc U V A,h1,← mul_assoc U _ V,h3]
    simp only [mul_assoc]
  · rw [mul_assoc (U*V),ha.third,← mul_assoc,mul_assoc U V,h4,← mul_assoc U _ V,h5]
    simp only [mul_assoc]

theorem Simple.weyl_z (h : Simple w a b A F) :
    weyl ℤ A F * A = -F * weyl ℤ A F ∧
      weyl ℤ A F * cartan w b = -cartan w b * weyl ℤ A F := by
  have hp := support_cartan h.plus b
  have hn := support_cartan h.minus b
  have he : pairing (-a) b = -pairing a b := (height b).map_neg _
  rw [h.pair,zsmul_eq_mul] at hp
  rw [he,h.pair,zsmul_eq_mul] at hn
  norm_num at hp hn
  apply weyl_aux
  · apply adjoint_step h.pos.1 (six_curve h.pos).1
    · linear_combination (norm := noncomm_ring) -hp
    · linear_combination (norm := noncomm_ring) h.bracket
  · apply adjoint_step (by rw [show (-F)^4 = F^4 by noncomm_ring,h.neg.1]) (six_curve h.neg).2
    · linear_combination (norm := noncomm_ring) -hn
    · linear_combination (norm := noncomm_ring) -h.bracket

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {I : Type} [Fintype I] [DecidableEq I] {A F X : Matrix I I ℤ}
variable {r : ℕ} {a b : Xr r} {w : I → Xr r}

def along (w : I → Xr r) (a : Xr r) (M : Matrix I I ℤ) :=
  ∀ x y, M x y ≠ 0 → ∃ n : ℤ, w x - w y = n • a

theorem support_along (h : support w a A) (n : ℕ) : along w a (divTerm ℤ A n) :=
  fun _ _ hxy => ⟨n,support_term ℤ h _ _ _ hxy⟩

omit [DecidableEq I] in
theorem along_mul (h : along w a A) (g : along w a F) : along w a (A*F) := by
  intro x y hxy
  rw [Matrix.mul_apply] at hxy
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨n,hn⟩ := h x z hx
  obtain ⟨m,hm⟩ := g z y hy
  refine ⟨n+m,?_⟩
  rw [add_smul,← hn,← hm]
  abel

theorem curve_along (h : support w a A) (t : ℤ) : along w a (curve ℤ A t) := by
  intro x y hxy
  by_contra hn
  have he : x ≠ y := by
    rintro rfl
    exact hn ⟨0,by simp⟩
  have hz (n) : divTerm ℤ A n x y = 0 := by
    by_contra hne
    exact hn (support_along h n x y hne)
  simp only [curve,Matrix.add_apply,Matrix.smul_apply,hz,smul_zero,add_zero] at hxy
  simp [he] at hxy

theorem Simple.weyl_weight_int (h : Simple w a b A F) (x y : I) (hne : weyl ℤ A F x y ≠ 0) :
    w x = reflWeight a b (w y) := by
  have hh := congrArg (fun M : Matrix I I ℤ => M x y) h.weyl_z.2
  simp only [cartan,Matrix.mul_diagonal,neg_mul,Matrix.neg_apply,Matrix.diagonal_mul] at hh
  have hp : pairing (w y) b = - pairing (w x) b :=
    mul_left_cancel₀ hne (by rw [hh,mul_neg,mul_comm (weyl ℤ A F x y)])
  have ht : along w a (curve ℤ F (-1)) := by
    intro p q h0
    obtain ⟨k,hk⟩ := curve_along h.minus _ p q h0
    exact ⟨-k,by rw [hk,neg_smul,smul_neg]⟩
  have hu := curve_along h.plus 1
  obtain ⟨k,hk⟩ := along_mul (along_mul hu ht) hu x y hne
  have h1 : height b (w x - w y) = height b (k • a) := congrArg _ hk
  rw [map_sub,map_zsmul,smul_eq_mul] at h1
  change pairing (w x) b - pairing (w y) b = k * pairing a b at h1
  rw [h.pair] at h1
  rw [show k = -pairing (w y) b by omega,neg_smul] at hk
  unfold reflWeight
  linear_combination (norm := abel) hk

variable (R : Type) [CommRing R]

theorem curve_map (A : Matrix I I ℤ) (t : ℤ) :
    (Int.castRingHom R).mapMatrix (curve ℤ A t) = curve R A t := by
  simp only [curve,map_add,map_one,map_zsmul,divTerm_int]
  unfold divTerm
  simp only [← Int.cast_smul_eq_zsmul R,Int.cast_pow]

theorem weyl_map (A F : Matrix I I ℤ) :
    (Int.castRingHom R).mapMatrix (weyl ℤ A F) = weyl R A F := by
  simp only [weyl,map_mul,curve_map R,Int.cast_neg,Int.cast_one]

theorem Simple.weyl_weight (h : Simple w a b A F) (x y : I) (hne : weyl R A F x y ≠ 0) :
    w x = reflWeight a b (w y) := by
  apply h.weyl_weight_int x y
  intro hz
  rw [← weyl_map] at hne
  simp [hz] at hne

theorem term_intertwine {e : ℤ} (ha : Divided A) (hf : Divided F)
    (he : X*A = e • (F*X)) (n : ℕ) :
    X * dividedZ A n = (e^n) • (dividedZ F n * X) := by
  have hp (m : ℕ) : X * A ^ m = (e^m) • (F^m * X) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,mul_assoc _ X A,he,mul_smul_comm,
        ← mul_assoc,← pow_succ,← mul_smul,← pow_succ]
  apply smul_right_injective (Matrix I I ℤ) (show (n.factorial:ℤ) ≠ 0 by positivity)
  dsimp only
  rw [← mul_smul_comm,fac_z ha,smul_comm (n.factorial:ℤ),← smul_mul_assoc,fac_z hf,hp]

theorem curve_intertwine {e : ℤ} (ha : Divided A) (hf : Divided F)
    (he : X*A = e • (F*X)) (z : R) :
    (Int.castRingHom R).mapMatrix X * curve R A z =
      curve R F (e*z) * (Int.castRingHom R).mapMatrix X := by
  have hh (n : ℕ) : (Int.castRingHom R).mapMatrix X * divTerm R A n =
      (e:R)^n • (divTerm R F n * (Int.castRingHom R).mapMatrix X) := by
    unfold divTerm
    rw [← map_mul,term_intertwine ha hf he,map_zsmul,map_mul,← Int.cast_smul_eq_zsmul R,Int.cast_pow]
  simp only [curve,mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,hh,smul_smul]
  simp only [pow_one,mul_pow,mul_comm z,mul_comm (z ^ 2),mul_comm (z ^ 3)]

theorem Simple.weyl_curve (h : Simple w a b A F) (z : R) :
    weyl R A F * curve R A z = curve R F (-z) * weyl R A F := by
  have he : weyl ℤ A F * A = (-1:ℤ) • (F * weyl ℤ A F) := by
    rw [h.weyl_z.1,neg_mul,neg_one_smul]
  simpa only [weyl_map,Int.cast_neg,Int.cast_one,neg_one_mul] using
    curve_intertwine R h.pos h.neg he z

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {I : Type} [Fintype I] [DecidableEq I] {A F : Matrix I I ℤ}
variable {r : ℕ} {a b : Xr r} {w : I → Xr r}

def cochar (K : Type) [Field K] (w : I → Xr r) (b : Xr r) (z : K) : Matrix I I K :=
  Matrix.diagonal fun i => z ^ pairing (w i) b

variable {K : Type} [Field K] {z : K}

theorem cochar_mul (w : I → Xr r) (b : Xr r) (x y : K) :
    cochar K w b x * cochar K w b y = cochar K w b (x*y) := by
  rw [cochar,cochar,cochar,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_zpow]

theorem cochar_one (w : I → Xr r) (b : Xr r) :
    cochar K w b (1:K) = 1 := by simp [cochar]

theorem tor_term (h : support w a A) (t : Xr r → K) (hm : ∀ u v, t (u+v) = t u * t v)
    (n : ℕ) :
    Matrix.diagonal (fun i => t (w i)) * divTerm K A n =
      t a ^ n • divTerm K A n * Matrix.diagonal (fun i => t (w i)) := by
  ext x y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases hz : divTerm K A n x y = 0
  · simp [hz]
  · have he := support_term K h n x y hz
    rw [natCast_zsmul] at he
    have hp (m) : t (m • a + w y) = t a ^ (m:ℕ) * t (w y) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [add_smul,one_smul,add_comm (m • a),add_assoc,hm,ih,pow_succ',mul_assoc]
    rw [sub_eq_iff_eq_add.mp he,hp]
    ring

theorem tor_curve (h : support w a A) (t : Xr r → K) (hm : ∀ u v, t (u+v) = t u * t v)
    (x : K) :
    Matrix.diagonal (fun i => t (w i)) * curve K A x =
      curve K A (t a*x) * Matrix.diagonal (fun i => t (w i)) := by
  simp only [curve,mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,
    tor_term h t hm,mul_pow,smul_smul,pow_one]
  simp only [mul_comm x (t a),mul_comm (x^2) ((t a)^2),mul_comm (x^3) ((t a)^3)]

theorem cochar_curve (h : support w a A) (b : Xr r) (hz : z ≠ 0) (x : K) :
    cochar K w b z * curve K A x =
      curve K A (z ^ pairing a b * x) * cochar K w b z :=
  tor_curve h (fun u => z ^ pairing u b) (fun u v => by rw [pair_add,zpow_add₀ hz]) x

def move (A F : Matrix I I ℤ) (z : K) : Matrix I I K :=
  curve K A z * curve K F (-z⁻¹) * curve K A z

theorem move_cancel (ha : Divided A) (hf : Divided F) (z : K) : move A F z * move A F (-z) = 1 := by
  simp only [move,inv_neg,neg_neg]
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (curve K A z) (curve K A (-z)),
      curve_mul_neg K ha,mul_one,mul_assoc _ (curve K F (-z⁻¹)) (curve K F z⁻¹),
      ← curve_add K hf,neg_add_cancel,curve_zero,mul_one,curve_mul_neg K ha]

theorem Simple.twist_weyl (h : Simple w a b A F) (hz : z ≠ 0) :
    cochar K w b z * weyl K A F = weyl K A F * cochar K w b z⁻¹ := by
  ext x y
  rw [cochar,cochar,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases he : weyl K A F x y = 0
  · simp [he]
  · rw [h.weyl_weight K x y he,reflWeight,pair_sub_mul,h.pair,
      show pairing (w y) b - pairing (w y) b * 2 = -pairing (w y) b by omega,
      inv_zpow,zpow_neg,mul_comm]

theorem Simple.scaling (h : Simple w a b A F) (hz : z ≠ 0) :
    move A F (z^2) = cochar K w b (z^2) * weyl K A F := by
  have hp (x : K) : cochar K w b z * curve K A x = curve K A (z^2*x) * cochar K w b z := by
    rw [cochar_curve h.plus b hz,h.pair]
    norm_num
  have hn (x : K) : cochar K w b z * curve K F x = curve K F ((z^2)⁻¹*x) * cochar K w b z := by
    rw [cochar_curve h.minus b hz,show pairing (-a) b = -pairing a b from (height b).map_neg _,
        h.pair,zpow_neg]
    norm_num
  have he : cochar K w b z * weyl K A F = move A F (z^2) * cochar K w b z := by
    unfold weyl move
    rw [← mul_assoc,← mul_assoc,hp,mul_one,mul_assoc _ (cochar K w b z) (curve K F (-1)),hn,mul_neg_one,← mul_assoc,mul_assoc _ (cochar K w b z) (curve K A 1),hp,mul_one,← mul_assoc]
  calc
    _ = move A F (z^2) * (cochar K w b z * cochar K w b z⁻¹) := by
      rw [cochar_mul,mul_inv_cancel₀ hz,cochar_one,mul_one]
    _ = cochar K w b z * weyl K A F * cochar K w b z⁻¹ := by rw [← mul_assoc,he]
    _ = _ := by rw [mul_assoc,← h.twist_weyl hz,← mul_assoc,cochar_mul,sq]

theorem Simple.move_eq [IsAlgClosed K] (h : Simple w a b A F) (hz : z ≠ 0) :
    move A F z = cochar K w b z * weyl K A F := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < (2 : ℕ) by decide)
  have hne : x ≠ 0 := by rintro rfl; simp at hx; exact hz hx.symm
  rw [← hx]
  exact h.scaling hne

variable [IsAlgClosed K]

theorem Simple.move_curve (h : Simple w a b A F) (hz : z ≠ 0) (t : K) :
    move A F z * curve K A t = curve K F (-(t/z^2)) * move A F z := by
  rw [h.move_eq hz,mul_assoc,h.weyl_curve K,← mul_assoc,cochar_curve h.minus b hz,
    show pairing (-a) b = -pairing a b from (height b).map_neg _,h.pair,zpow_neg,mul_assoc]
  congr 2
  norm_num [div_eq_mul_inv,mul_comm]

theorem Simple.move_pair (h : Simple w a b A F) (hz : z ≠ 0) {q : K} (hq : q ≠ 0) :
    move A F z * move A F (-(z/q)) = cochar K w b q := by
  have hm : move A F z = cochar K w b q * move A F (z/q) := by
    rw [h.move_eq hz,h.move_eq (div_ne_zero hz hq),← mul_assoc,cochar_mul,
      mul_div_cancel₀ z hq]
  rw [hm,mul_assoc,move_cancel h.pos h.neg,mul_one]

theorem Simple.exchange (h : Simple w a b A F) (x y : K) (hq : 1 + x*y ≠ 0) :
    curve K A x * curve K F y =
      curve K F (y/(1+x*y)) * cochar K w b (1+x*y) * curve K A (x/(1+x*y)) := by
  by_cases hx : x = 0
  · simp [hx,curve_zero,cochar_one]
  let q := 1+x*y
  have hq' : q ≠ 0 := hq
  have h1 : -(x⁻¹) + -( -(x/q))⁻¹ = y := by unfold q;field_simp;ring
  have h2 : -((x/q-x) / x^2) = y/q := by
    change -((x/(1+x*y)-x) / x^2) = y/(1+x*y)
    field_simp
    ring
  have hp : curve K A x * curve K F y * curve K A (-(x/q)) =
      move A F x * curve K A (x/q-x) * move A F (-(x/q)) := by
    unfold move
    rw [mul_assoc _ (curve K A x) (curve K A (x/q-x)),← curve_add K h.pos,
      show x + (x/q-x) = x/q by ring]
    simp only [mul_assoc]
    rw [← mul_assoc (curve K A (x/q)) (curve K A (-(x/q))),
      curve_mul_neg K h.pos,one_mul,← mul_assoc (curve K F _) (curve K F _),
      ← curve_add K h.neg,h1]
  rw [h.move_curve hx,h2,mul_assoc (curve K F _),h.move_pair hx hq'] at hp
  calc
    _ = curve K A x * curve K F y * curve K A (-(x/q)) * curve K A (x/q) := by
      rw [mul_assoc _ (curve K A (-(x/q))) (curve K A (x/q)),← curve_add K h.pos,
        neg_add_cancel,curve_zero,mul_one]
    _ = _ := by rw [hp]


end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {I : Type} [Fintype I] [DecidableEq I] {A F : Matrix I I ℤ}
variable (K : Type) [CommRing K]

theorem curve_comm (ha : Divided A) (hf : Divided F) (h : Commute A F) (x y : K) :
    curve K A x * curve K F y = curve K F y * curve K A x := by
  have hd (n : ℕ) : dividedZ A n * F = F * dividedZ A n := by
    have h' : F * A = (1:ℤ) • (A * F) := by rw [one_smul, h.eq]
    simpa using (term_intertwine ha ha h' n).symm
  have hc (n : ℕ) : divTerm K A n * curve K F y = curve K F y * divTerm K A n := by
    have h' : dividedZ A n * F = (1:ℤ) • (F * dividedZ A n) := by rw [one_smul,hd]
    simpa only [divTerm,Int.cast_one,one_mul] using curve_intertwine K hf hf h' y
  let T := curve K F y
  change curve K A x * T = T * curve K A x
  rw [curve]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,T,hc]

theorem cu_inv (ha : Divided A) (x : K) :
    (curveUnit K A ha x)⁻¹ = curveUnit K A ha (-x) := Units.ext rfl

theorem cu_zero (ha : Divided A) : curveUnit K A ha 0 = 1 :=
  Units.ext (curve_zero K A)

theorem cu_add (ha : Divided A) (x y : K) :
    curveUnit K A ha (x+y) = curveUnit K A ha x * curveUnit K A ha y :=
  Units.ext (curve_add K ha x y)

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Module
open scoped Classical
variable {r : ℕ} {D E : Finset (Xr r × Xr r)} (d : Data D) (B : d.system.Base)

theorem connected_add (i j k : ↥D) (he : d.system.root k = d.system.root i + d.system.root j) :
    part D k.val = part D i.val ∧ part D k.val = part D j.val := by
  have step (a b : ↥D) (h : d.system.root k = d.system.root a + d.system.root b) :
      part D k.val = part D a.val := by
    by_contra hne
    have hh (l : ↥D) := congrArg (liftForm (D:=D) l.val.2) h
    have aux (l : ↥D) : pairing k.val.1 l.val.2 =
        pairing a.val.1 l.val.2 + pairing b.val.1 l.val.2 := by
      have e := hh l
      rw [map_add] at e
      change liftForm _ (d.liftRoot k) = liftForm _ (d.liftRoot a) + liftForm _ (d.liftRoot b) at e
      rw [d.lift_eq,d.lift_eq,d.lift_eq] at e
      exact_mod_cast e
    have hkb : part D k.val = part D b.val := by
      by_contra hn
      have h' := aux k
      rw [d.orthogonal a.property k.property (Ne.symm hne),
        d.orthogonal b.property k.property (Ne.symm hn),d.pair _ k.property] at h'
      omega
    have h' := aux a
    rw [d.orthogonal k.property a.property hne,d.pair _ a.property,
      d.orthogonal b.property a.property (by rw [← hkb];exact hne)] at h'
    omega
  exact ⟨step i j he,step j i (he.trans (add_comm _ _))⟩

theorem component_base (e : Data E) (inc : E ⊆ D) (hs : Closed D (· ∈ E)) :
    ∃ C : e.system.Base, ∀ i : ↥E, i ∈ C.support ↔
      (⟨i.val,inc i.property⟩ : ↥D) ∈ B.support := by
  let f : ↥E → ↥D := fun i => ⟨i.val,inc i.property⟩
  let s : Set ↥E := {i | f i ∈ B.support}
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun i : ↥D => i.val) h)
  let g : ↥s → ↥B.support := fun i => ⟨f i.val,i.property⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hl : LinearIndepOn ℚ e.system.root s := by
    apply LinearIndependent.of_comp (V E).subtype
    exact (B.linearIndepOn_root.linearIndependent.comp g hg).map' (V D).subtype
      (Submodule.ker_subtype _)
  let A := AddSubmonoid.closure (e.system.root '' s)
  have pos (k : ↥D) (h : B.IsPos k) : ∀ hk : k.val ∈ E, e.system.root ⟨k.val,hk⟩ ∈ A := by
    refine h.induction_on_add (p:=fun k => ∀ hk : k.val ∈ E, e.system.root ⟨k.val,hk⟩ ∈ A)
      (fun i hi hi' => AddSubmonoid.subset_closure ⟨⟨i.val,hi'⟩,hi,rfl⟩) ?_
    intro i j l he ih hj hl'
    obtain ⟨hi',hj'⟩ := d.connected_add i j l he
    have mem (a : ↥D) (ha : part D l.val = part D a.val) : a.val ∈ E :=
      (mem_part.mp (show a.val ∈ part D l.val by rw [ha]; exact part_self a.property)).2 _ hs hl'
    have ee : e.system.root ⟨l.val,hl'⟩ =
        e.system.root ⟨i.val,mem i hi'⟩ + e.system.root ⟨j.val,mem j hj'⟩ := by
      exact Subtype.ext (congrArg (fun v : V D => v.val) he)
    rw [ee]
    exact A.add_mem (ih _) (AddSubmonoid.subset_closure ⟨⟨j.val,mem j hj'⟩,hj,rfl⟩)
  have cl (k : ↥E) : e.system.root k ∈ A ∨ -e.system.root k ∈ A := by
    let := d.system.indexNeg
    rcases RootPairing.Base.IsPos.or_neg B (f k) with h|h
    · exact Or.inl (pos _ h k.property)
    have ee : d.system.root (-(f k)) = -d.system.root (f k) := by simp
    have h' : (-(f k)).val ∈ E := by
      apply hs _ (inc k.property) k.property _ (-(f k)).property
      intro hz
      have hh := congrArg (liftForm (D:=D) k.val.2) ee
      rw [map_neg] at hh
      change liftForm _ (d.liftRoot _) = -liftForm _ (d.liftRoot (f k)) at hh
      rw [d.lift_eq,d.lift_eq,d.pair _ (f k).property,
        (d.pairing_zero (inc k.property) (-(f k)).property).mp hz] at hh
      norm_num at hh
    have hneg : e.system.root ⟨(-(f k)).val,h'⟩ = -e.system.root k := by
      exact Subtype.ext (congrArg (fun v : V D => v.val) ee)
    exact Or.inr (hneg ▸ pos _ h h')
  exact ⟨RootPairing.Base.mk' e.system s hl cl,fun i => by simp [RootPairing.Base.mk',s,f]⟩
end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Module
open scoped Classical
variable {r : ℕ} {D E : Finset (Xr r × Xr r)} {d : Data D} (B : d.system.Base)

abbrev xp (i : B.support) := i.val.val.1
abbrev yp (i : B.support) := i.val.val.2

structure Packet (I : Type) [Fintype I] [DecidableEq I] where
  w : I → Xr r
  up : ↥B.support → Matrix I I ℤ
  dn : ↥B.support → Matrix I I ℤ
  rank : ∀ i, Simple w (xp B i) (yp B i) (up i) (dn i)
  cross : ∀ i j, i ≠ j → Commute (up i) (dn j)

theorem divided_sq {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} (h : A^2 = 0) :
    Divided A := by
  have vanish (k : ℕ) : A^(k+2) = 0 := by rw [pow_add,h,mul_zero]
  refine ⟨vanish 2,?_⟩
  rintro (_|_|k) x y
  · simp
  · simp
  · rw [vanish]; simp

theorem neq_pair (i j : B.support) (hn : i ≠ j) : pairing (xp B i) (yp B j) ≤ 0 := by
  have hh := B.pairingIn_le_zero_of_ne (show i.val ≠ j.val from fun h => hn (Subtype.ext h))
    i.property j.property
  have he := d.system.algebraMap_pairingIn ℤ i.val j.val
  rw [d.system_pair] at he
  have hz : d.system.pairingIn ℤ i.val j.val = pairing (xp B i) (yp B j) :=
    Int.cast_injective (α:=ℚ) he
  exact hz ▸ hh

def smallPacket (W : Finset (Xr r)) (h : ∀ p ∈ D, RootString W p.1 p.2) :
    Packet B ↥W where
  w := Subtype.val
  up i := stepMatrix ℤ W (xp B i)
  dn i := stepMatrix ℤ W (-xp B i)
  rank i := by
    have hs : RootString W (xp B i) (yp B i) := h _ i.val.property
    refine ⟨hs.pair, divided_sq (step_sq ℤ hs), divided_sq (step_sq ℤ hs.neg),
      fun x y => step_weight ℤ x y,fun x y => step_weight ℤ x y,?_⟩
    simpa [cartan] using step_bracket ℤ hs
  cross i j hn := simple_commute ℤ (h _ i.val.property) (h _ j.val.property)
    (neq_pair B _ _ (Ne.symm hn)) (neq_pair B _ _ hn)

theorem zero_simple {I : Type} [Fintype I] [DecidableEq I] {w : I → Xr r} (i : B.support)
    (h : ∀ x, pairing (w x) (yp B i) = 0) : Simple w (xp B i) (yp B i) 0 0 := by
  have hh : Divided (0 : Matrix I I ℤ) := divided_sq (by simp)
  exact ⟨d.pair _ i.val.property,hh,hh,by simp [support],by simp [support],by simp [cartan,h]⟩

theorem simple_geck (i : B.support) : Simple (Gweight B) (xp B i) (yp B i) (posZ i) (negZ i) := by
  have ep : Gpos ℤ i = posZ i := by ext; simp [Gpos]
  have en : Gneg ℤ i = negZ i := by ext; simp [Gneg]
  refine ⟨d.pair _ i.val.property,pos_divided i,neg_divided i,?_,?_,?_⟩
  · rw [← ep]; exact Gpos_support ℤ i
  · rw [← en]; exact Gneg_support ℤ i
  · rw [← ep,← en]; simpa [cartan,yp] using Gbracket ℤ i

theorem restrict_geck (e : Data E) (inc : E ⊆ D) (hs : Closed D (· ∈ E)) (ha : Atom E) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (p : Packet B I),
      (∀ x ∈ E, x.1 ∈ Set.range p.w) ∧
      (∀ i : B.support, i.val.val ∈ E → ∀ K : Type, ∀ [CommRing K] [Nontrivial K],
        (Int.castRingHom K).mapMatrix (p.up i) ≠ 0 ∧
        (Int.castRingHom K).mapMatrix (p.dn i) ≠ 0) := by
  obtain ⟨C,hC⟩ := d.component_base B e inc hs
  let f : ∀ i : B.support, i.val.val ∈ E → ↥C.support :=
    fun i hi => ⟨⟨i.val.val,hi⟩,(hC _).mpr i.property⟩
  let up := fun i : B.support => if h : i.val.val ∈ E then posZ (f i h) else 0
  let dn := fun i : B.support => if h : i.val.val ∈ E then negZ (f i h) else 0
  have hr (i : B.support) : Simple (Gweight C) (xp B i) (yp B i) (up i) (dn i) := by
    by_cases h : i.val.val ∈ E
    · simp only [up,dn,dif_pos h]
      exact simple_geck C (f i h)
    · simp only [up,dn,dif_neg h]
      refine zero_simple B i ?_
      rintro (x|x)
      · simp [Gweight,pairing]
      · by_contra hn
        exact h (hs _ (inc x.property) x.property _ i.val.property hn)
  have hx (i j : B.support) (hn : i ≠ j) : Commute (up i) (dn j) := by
    unfold up dn
    split_ifs with hi hj
    · have hne : f i hi ≠ f j hj := fun h => hn
        (Subtype.ext (Subtype.ext (congrArg (fun a : C.support => a.val.val) h)))
      exact cast_inj (by rw [map_mul,map_mul,posQ,negQ]; exact e.commutator ha C hne)
    all_goals simp [Commute,SemiconjBy]
  refine ⟨Idx C,inferInstance,inferInstance,⟨Gweight C,up,dn,hr,hx⟩,
    fun x hx => ⟨.inr ⟨x,hx⟩,rfl⟩,?_⟩
  intro i hi K _ _
  dsimp only
  rw [show up i = _ from dif_pos hi,show dn i = _ from dif_pos hi]
  exact ⟨Gpos_ne K _,Gneg_ne K _⟩

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Matrix
open scoped Classical

variable {r : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {M : ∀ j, Matrix (I j) (I j) ℤ}

theorem joined_div (h : ∀ j, Divided (M j)) : Divided (blockDiagonal' M) := by
  constructor
  · rw [← blockDiagonal'_pow,show M ^ 4 = 0 from funext fun j => (h j).1,blockDiagonal'_zero]
  · rintro n ⟨i,x⟩ ⟨j,y⟩
    rw [← blockDiagonal'_pow]
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact (h i).2 n x y
    rw [blockDiagonal'_apply_ne _ _ _ e]
    exact dvd_zero _

theorem joined_support {w : ∀ j, I j → Xr r} {a : Xr r} (h : ∀ j, support (w j) a (M j)) :
    support (fun x => w x.1 x.2) a (blockDiagonal' M) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hne
  by_cases e : i = j
  · subst j
    rw [blockDiagonal'_apply_eq] at hne
    exact h i _ _ hne
  exact (hne (blockDiagonal'_apply_ne _ _ _ e)).elim

theorem joined_ne (K : Type) [CommRing K] (i : J)
    (h : (Int.castRingHom K).mapMatrix (M i) ≠ 0) :
    (Int.castRingHom K).mapMatrix (blockDiagonal' M) ≠ 0 := by
  intro hz
  apply h
  ext x y
  have he := congrArg (fun A : Matrix (Σ j, I j) (Σ j, I j) K => A ⟨i,x⟩ ⟨i,y⟩) hz
  simpa using he

def joinPacket (p : ∀ j, Packet B (I j)) : Packet B (Σ j, I j) where
  w x := (p x.1).w x.2
  up i := blockDiagonal' fun j => (p j).up i
  dn i := blockDiagonal' fun j => (p j).dn i
  rank i := by
    refine ⟨d.pair _ i.val.property,joined_div (fun j => ((p j).rank i).pos),
      joined_div (fun j => ((p j).rank i).neg),
      joined_support (w:=fun j => (p j).w) (fun j => ((p j).rank i).plus),
      joined_support (w:=fun j => (p j).w) (fun j => ((p j).rank i).minus),?_⟩
    rw [← blockDiagonal'_mul,← blockDiagonal'_mul,← blockDiagonal'_sub]
    have he : ((fun j => (p j).up i) * (fun j => (p j).dn i) -
        (fun j => (p j).dn i) * (fun j => (p j).up i)) = fun j => cartan (p j).w (yp B i) :=
      funext fun j => ((p j).rank i).bracket
    erw [he]
    unfold cartan
    rw [blockDiagonal'_diagonal]
  cross i l h := by
    change _ * _ = _ * _
    rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun j => ((p j).cross i l h).eq)

def seen {I : Type} [Fintype I] [DecidableEq I] (p : Packet B I) (i : B.support) :=
  ∀ K : Type, ∀ [CommRing K] [Nontrivial K],
    (Int.castRingHom K).mapMatrix (p.up i) ≠ 0 ∧ (Int.castRingHom K).mapMatrix (p.dn i) ≠ 0

theorem available (d : Data D) (B : d.system.Base) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (p : Packet B I),
      Nonempty I ∧ Submodule.span ℤ (Set.range p.w) = ⊤ ∧ ∀ i, seen p i := by
  obtain ⟨W,hW,hg⟩ := generators d.pair d.refl
  have ht : ∀ x ∈ D, RootString (insert 0 W) x.1 x.2 := by
    intro x hx
    have H := hW x hx
    refine ⟨H.pair,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|ha
      · simp [pairing]
      exact H.bound y ha
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|ha
      · simp [reflWeight,pairing]
      exact Finset.mem_insert_of_mem (H.reflect y ha)
  let need : Option ↥D → Set (Xr r) := fun j =>
    match j with
    | .none => ↑(insert 0 W)
    | .some x => {x.val.1}
  have key (j : Option ↥D) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (p : Packet B I),
      need j ⊆ Set.range p.w ∧ ∀ i : B.support, j = some i.val → seen p i := by
    cases j with
    | none =>
      refine ⟨_,_,_,smallPacket B _ ht,fun x h => ⟨⟨x,h⟩,rfl⟩,?_⟩
      simp
    | some x =>
      have hc := d.partition (show part D x.val ∈ pieces D from Finset.mem_image_of_mem _ x.property)
      obtain ⟨I,t,u,p,hv,hn⟩ := restrict_geck B hc.1 part_sub part_closed hc.2
      refine ⟨I,t,u,p,?_,?_⟩
      · intro y hy
        have he : y = x.val.1 := hy
        exact he.symm ▸ hv _ (part_self x.property)
      · intro i he
        have he' := Option.some.inj he
        subst x
        exact hn _ (part_self i.val.property)
  choose I t u p h hm using key
  letI : ∀ j, Fintype (I j) := t
  letI : ∀ j, DecidableEq (I j) := u
  let P := joinPacket p
  have sub (j) : need j ⊆ Set.range P.w := by
    intro x hx
    obtain ⟨y,rfl⟩ := h j hx
    exact ⟨⟨j,y⟩,rfl⟩
  refine ⟨_,_,_,P,?_,?_,?_⟩
  · obtain ⟨y,_⟩ := sub none (show (0 : Xr r) ∈ insert 0 W from Finset.mem_insert_self _ _)
    exact ⟨y⟩
  · apply top_unique
    intro x _
    refine Submodule.span_mono (R:=ℤ) ?_ (hg x)
    intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact sub none (Finset.mem_insert_of_mem hy)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact sub (some ⟨q,hq⟩) rfl
  · intro i K _ _
    have hne := hm (some i.val) i rfl K
    exact ⟨joined_ne (M:=fun j => (p j).up i) K (some i.val) hne.1,
      joined_ne (M:=fun j => (p j).dn i) K (some i.val) hne.2⟩

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Matrix
open scoped Classical

variable {r : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin n)

theorem transDiv (M : Matrix I I ℤ) (h : Divided M) : Divided (reindexRingEquiv ℤ e M) := by
  refine ⟨by rw [← map_pow,h.1,map_zero],?_⟩
  intro l i j
  rw [← map_pow]
  exact h.2 _ (e.symm i) (e.symm j)

def transPacket (p : Packet B I) : Packet B (Fin n) where
  w := p.w ∘ e.symm
  up i := reindexRingEquiv ℤ e (p.up i)
  dn i := reindexRingEquiv ℤ e (p.dn i)
  rank i := by
    have h := p.rank i
    refine ⟨h.pair,transDiv _ _ h.pos,transDiv _ _ h.neg,
      fun x y => h.plus (e.symm x) (e.symm y),fun x y => h.minus (e.symm x) (e.symm y),?_⟩
    rw [← map_mul,← map_mul,← map_sub,h.bracket]
    ext x y
    simp [cartan,diagonal_apply]
  cross i j h := (p.cross i j h).map _

theorem finitePacket (d : Data D) (B : d.system.Base) :
    ∃ (n : ℕ) (p : Packet B (Fin n)),
      0 < n ∧ Submodule.span ℤ (Set.range p.w) = ⊤ ∧ ∀ i, seen p i := by
  obtain ⟨I,T,U,p,hI,hS,hv⟩ := available d B
  let e := Fintype.equivFin I
  refine ⟨_,transPacket e p,Fintype.card_pos,?_,?_⟩
  · change Submodule.span ℤ (Set.range (p.w ∘ e.symm)) = ⊤
    rw [Set.range_comp,e.symm.surjective.range_eq,Set.image_univ,hS]
  · intro i K _ _
    have hh (M : Matrix I I ℤ) (h : (Int.castRingHom K).mapMatrix M ≠ 0) :
        (Int.castRingHom K).mapMatrix (reindexRingEquiv ℤ e M) ≠ 0 := by
      intro hz
      apply h
      ext x y
      have he := congrArg (fun A : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) K =>
        A (e x) (e y)) hz
      simpa only [coe_reindexRingEquiv, RingHom.mapMatrix_apply,Matrix.map_apply,
        reindex_apply,submatrix_apply,Equiv.symm_apply_apply,Matrix.zero_apply] using he
    exact ⟨hh _ (hv i K).1,hh _ (hv i K).2⟩
end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Matrix hiding zpow_mul
open PinWord
open scoped Classical

variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))
variable {τ : SplitPoints r K →* MatGroup n K}

def tau (K : Type) [Field K] (w : Fin n → Xr r) : SplitPoints r K →* MatGroup n K where
  toFun t := ⟨PinMatrix.T w t,Matrix.diagonal (fun i => ((PinMatrix.ev t (w i))⁻¹).val),by
    simp [PinMatrix.T,diagonal_mul_diagonal],by simp [PinMatrix.T,diagonal_mul_diagonal]⟩
  map_one' := by apply Units.ext; change PinMatrix.T _ _ = 1; simp [PinMatrix.T,PinMatrix.ev]
  map_mul' s t := by
    apply Units.ext
    change PinMatrix.T w (s*t) = PinMatrix.T w s * PinMatrix.T w t
    simp [PinMatrix.T,diagonal_mul_diagonal,PinMatrix.ev_mul]

theorem tau_val (t : SplitPoints r K) : (tau K w t).val = PinMatrix.T w t := rfl

theorem cochar_in (b : Xr r) (t : K) (ht : t ≠ 0) :
    (tau K w (fun i => (Units.mk0 t ht)^b i)).val = cochar K w b t := by
  rw [tau_val,PinMatrix.T,cochar]
  congr 1
  funext i
  unfold PinMatrix.ev
  have hh : (∏ j, (Units.mk0 t ht ^ b j) ^ w i j) =
      Units.mk0 t ht ^ pairing (w i) b := by
    simp only [pairing,← zpow_mul,mul_comm (b _)]
    exact PinMatrix.prod_zpow_sum _ (fun j => w i j * b j) _
  rw [hh,Units.val_zpow_eq_zpow_val]
  rfl

def U (K : Type) [Field K] (p : Packet B (Fin n)) (i : B.support) (x : K) :=
  curveUnit K (p.up i) (p.rank i).pos x
def Vn (K : Type) [Field K] (p : Packet B (Fin n)) (i : B.support) (x : K) :=
  curveUnit K (p.dn i) (p.rank i).neg x

theorem normalizeCurve {a : Xr r} {A : Matrix (Fin n) (Fin n) ℤ} (ha : Divided A)
    (hs : support w a A) (t : SplitPoints r K) (x : K) :
    tau K w t * curveUnit K A ha x * (tau K w t)⁻¹ =
      curveUnit K A ha ((PinMatrix.ev t a).val * x) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Units.ext
  exact tor_curve hs (fun u => (PinMatrix.ev t u).val)
    (fun u v => by rw [PinMatrix.ev_add,Units.val_mul]) x

theorem norm_closed {J : Type} (F : J → K → MatGroup n K)
    (g : MatGroup n K) (h : ∀ j x, ∃ y, g * F j x * g⁻¹ = F j y)
    (l) (hl : l ∈ family F) : g * l * g⁻¹ ∈ family F := by
  have hx : family F ≤ (family F).comap (MulAut.conj g).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,x,rfl⟩
    change g * F j x * g⁻¹ ∈ family F
    obtain ⟨y,hy⟩ := h j x
    rw [hy]
    exact Subgroup.subset_closure (k:=values F) ⟨j,y,rfl⟩
  exact hx hl

theorem rank_rules [IsAlgClosed K] :
    Rules (tau K p.w).range (U K p) (Vn K p) where
  invU i x := cu_inv K _ x
  invV i x := cu_inv K _ x
  normU := by
    rintro _ ⟨t,rfl⟩ l hl
    rw [← map_inv]
    have hh := norm_closed (U K p) (tau K p.w t⁻¹)
      (fun j x => ⟨_,normalizeCurve _ (p.rank j).plus t⁻¹ x⟩) l hl
    rwa [← map_inv,inv_inv] at hh
  normV := by
    rintro _ ⟨t,rfl⟩ l hl
    exact norm_closed (Vn K p) (tau K p.w t)
      (fun j x => ⟨_,normalizeCurve _ (p.rank j).minus t x⟩) l hl
  exchange := by
    intro i a j
    have hm (x : K) : U K p i x ∈ family (U K p) :=
      Subgroup.subset_closure (k:=values (U K p)) ⟨i,x,rfl⟩
    by_cases e : i = j
    · subst j
      refine ⟨a,fun t ht => ⟨_,⟨fun l => (Units.mk0 _ ht)^yp B i l,rfl⟩,_,hm (a/(1+a*t)),?_⟩⟩
      apply Units.ext
      simp only [Units.val_mul,cochar_in]
      exact (p.rank i).exchange a t ht
    · refine ⟨0,fun t _ => ⟨1,(tau K p.w).range.one_mem,_,hm a,?_⟩⟩
      rw [zero_mul,add_zero,div_one,mul_one]
      apply Units.ext
      exact curve_comm K (p.rank i).pos (p.rank j).neg (p.cross i j e) a t

def words (K : Type) [Field K] (p : Packet B (Fin n)) :=
  Subgroup.closure (gens (tau K p.w).range (U K p) (Vn K p))
def group (K : Type) [Field K] (p : Packet B (Fin n)) := PinDense.hull (words K p)

theorem tin : (tau K p.w).range ≤ group K p := fun _ h =>
  PinDense.le_hull _ (Subgroup.subset_closure (k:=gens (tau K p.w).range (U K p) (Vn K p)) (Or.inl h))
theorem pos_in (i : B.support) (x : K) : U K p i x ∈ group K p :=
  PinDense.le_hull _ (Subgroup.subset_closure (k:=gens (tau K p.w).range (U K p) (Vn K p))
    (Or.inr (Or.inl ⟨i,x,rfl⟩)))
theorem neg_in (i : B.support) (x : K) : Vn K p i x ∈ group K p :=
  PinDense.le_hull _ (Subgroup.subset_closure (k:=gens (tau K p.w).range (U K p) (Vn K p))
    (Or.inr (Or.inr ⟨i,x,rfl⟩)))

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

open MvPolynomial
variable {A : Matrix (Fin n) (Fin n) ℤ} (ha : Divided A)

theorem first (A : Matrix (Fin n) (Fin n) ℤ) :
    divTerm K A 1 = (Int.castRingHom K).mapMatrix A := by
  unfold divTerm
  congr 1
  ext; simp [dividedZ]

theorem initial (K : Type) [Field K] {A : Matrix (Fin n) (Fin n) ℤ} (ha : Divided A) :
    ∃ P : MatrixSlot n → MvPolynomial Unit K,
      (∀ t i, eval t (P i) = entriesInv (curveUnit K A ha (t ())) i) ∧
      ∀ i, jet (0 : Unit → K) 1 (P i) = dir (divTerm K A 1) i := by
  let f (i j : Fin n) (x : MvPolynomial Unit K) :=
    C ((1 : Sq K n) i j) + x * C (divTerm K A 1 i j) +
      (x*x) * C (divTerm K A 2 i j) + (x*x*x) * C (divTerm K A 3 i j)
  refine ⟨fun a => f a.2.1 a.2.2 (if a.1 then X () else C (-1) * X ()),?_,?_⟩
  · rintro t ⟨b,i,j⟩
    cases b <;> simp [entriesInv,f,curveUnit,curve,pow_succ]
  · rintro ⟨b,i,j⟩
    cases b <;> simp only [f,Bool.false_eq_true,↓reduceIte,jet_add,jet_mul,jet_C,jet_X] <;> simp [dir]

theorem to_uni (f : MvPolynomial Unit K) :
    ∃ q : Polynomial K, ∀ x : K, eval (fun _ => x) f = q.eval x := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,by simp⟩
  | add _ _ hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul_X _ _ hp =>
    obtain ⟨p,hp⟩ := hp
    exact ⟨p * Polynomial.X,by simp [hp]⟩

theorem ev_curve (q : Reg n K) :
    ∃ f : Polynomial K, ∀ t, PinDense.ev q (curveUnit K A ha t) = f.eval t := by
  obtain ⟨P,hP,_⟩ := initial K ha
  obtain ⟨f,hf⟩ := to_uni (bind₁ P q)
  refine ⟨f,fun t => ?_⟩
  rw [← hf,eval_bind]; simp only [hP]; rfl

theorem pos_pinned [Infinite K] {H : Subgroup (MatGroup n K)} {a : Xr r}
    (hs : support w a A) (hne : (Int.castRingHom K).mapMatrix A ≠ 0)
    (hin : ∀ x, curveUnit K A ha x ∈ H) : pinning H w a (divTerm K A 1) := by
  refine ⟨by rw [first]; exact hne,?_,?_⟩
  · intro i j h
    simpa using support_term K hs 1 i j h
  · intro q hq
    obtain ⟨P,hP,hjet⟩ := initial K ha
    have hz : bind₁ P q = 0 := by
      apply MvPolynomial.funext
      intro t
      rw [eval_bind,map_zero]
      simp only [hP]
      exact hq _ (hin _)
    have hb : (fun i => eval (0 : Unit → K) (P i)) = Orbit4.base K n := by
      funext i
      rw [hP,show (0 : Unit → K) () = 0 from rfl,cu_zero]; rfl
    have hh := congrArg (jet (0 : Unit → K) 1) hz
    rw [jet_bind,hb,funext hjet] at hh
    simpa [jet] using hh

def lineGroup (K : Type) [Field K] {A : Matrix (Fin n) (Fin n) ℤ} (ha : Divided A) :
    Subgroup (MatGroup n K) where
  carrier := Set.range (curveUnit K A ha)
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,cu_add K ha x y⟩
  one_mem' := ⟨0,cu_zero K ha⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨-x,(cu_inv K ha x).symm⟩

theorem line_irred (K : Type) [Field K] [Infinite K] {A : Matrix (Fin n) (Fin n) ℤ}
    (ha : Divided A) : ZIrreducible (lineGroup K ha) := by
  rintro f g ⟨_,⟨x,rfl⟩,hx⟩ ⟨_,⟨y,rfl⟩,hy⟩
  obtain ⟨F,hF⟩ := ev_curve ha f
  obtain ⟨G,hG⟩ := ev_curve ha g
  have hn : F * G ≠ 0 := by
    apply mul_ne_zero
    · exact fun h => hx ((hF x).trans (by simp [h]))
    · exact fun h => hy ((hG y).trans (by simp [h]))
  obtain ⟨t,ht⟩ := not_forall.mp (mt Polynomial.funext (show F * G ≠ (0:Polynomial K) from hn))
  rw [Polynomial.eval_mul,Polynomial.eval_zero,← hF,← hG] at ht
  exact ⟨_,⟨t,rfl⟩,mul_ne_zero_iff.mp ht⟩

variable [IsAlgClosed K]
theorem word_dense (f : Reg n K)
    (hf : ∀ x, cell (tau K p.w).range (U K p) (Vn K p) x → PinDense.ev f x = 0)
    (x) (hx : x ∈ group K p) : PinDense.ev f x = 0 := by
  apply hx f
  intro y hy
  refine PinWord.dense (rank_rules p) ?_ hf hy
  intro g l i
  obtain ⟨q,hq⟩ := ev_curve (p.rank i).neg (PinDense.left g (PinDense.right l f))
  exact ⟨q,fun t => by rw [← hq,PinDense.ev_left,PinDense.ev_right];rfl⟩

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

theorem span_formula (hs : Submodule.span ℤ (Set.range w) = ⊤) (x : Xr r) :
    ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j := by
  obtain ⟨e,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (show x ∈ Submodule.span ℤ (Set.range w) by rw [hs];trivial)
  exact ⟨e,fun j => by simpa [Finset.sum_apply] using congrFun he.symm j⟩

theorem littleT (K : Type) [Field K] (hs : Submodule.span ℤ (Set.range w) = ⊤) :
    ∃ T : TorusChart r (tau K w).range, T.t = tau K w := by
  obtain ⟨τ,he,hin,hi,hr,hinv,hm⟩ := PinMatrix.torus_entry (tau K w).range w
    (span_formula hs) (fun t => ⟨_,⟨t,rfl⟩,rfl⟩) (by rintro _ ⟨t,rfl⟩ _;exact ⟨t,rfl⟩)
  exact ⟨⟨τ,hin,hi,hr,hinv,hm⟩,MonoidHom.ext fun t => Units.ext (he t)⟩

theorem irred [IsAlgClosed K] (hs : Submodule.span ℤ (Set.range p.w) = ⊤) :
    ZIrreducible (group K p) := by
  apply PinDense.hull_irred
  apply PinDense.generated_irred
  intro g hg
  rcases hg with h|⟨i,x,rfl⟩|⟨i,x,rfl⟩
  · obtain ⟨T,hT⟩ := littleT K hs
    refine ⟨(tau K p.w).range, fun _ h => Subgroup.subset_closure (Or.inl h),h,?_⟩
    rw [← hT]
    exact torus_irred T
  · refine ⟨lineGroup K (p.rank i).pos,?_,⟨x,rfl⟩,line_irred _ _⟩
    rintro _ ⟨y,rfl⟩
    exact Subgroup.subset_closure (Or.inr (Or.inl ⟨i,y,rfl⟩))
  · refine ⟨lineGroup K (p.rank i).neg,?_,⟨x,rfl⟩,line_irred _ _⟩
    rintro _ ⟨y,rfl⟩
    exact Subgroup.subset_closure (Or.inr (Or.inr ⟨i,y,rfl⟩))
end
end MinWeights.Data
