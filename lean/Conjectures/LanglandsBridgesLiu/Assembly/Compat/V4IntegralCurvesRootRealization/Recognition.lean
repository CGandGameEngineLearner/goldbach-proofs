-- Adapted from community proof Conjectures.LanglandsBridges.V4IntegralCurvesRootRealization.Recognition.
-- Source revision d0c6131b52d870a2f0a635b560b87052ed12d9b2, original SHA256 4377d692baaebbd6dc3dbd0a176332cf9a9d2d68dab0d15b896c09f94d216452.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4IntegralCurvesRootRealization.Representation

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open Module

variable {r : ℕ} {D : Finset (Xr r × Xr r)} (d : Data D) (B : d.system.Base)

def Pos (x : Xr r) := ∃ f : ↥B.support → ℕ, x = ∑ i, f i • i.val.val.1

theorem coord_exists (j : ↥B.support) :
    ∃ L : Xr r →+ ℚ, ∀ i : ↥B.support, L i.val.val.1 = if i = j then 1 else 0 := by
  classical
  obtain ⟨g,hg⟩ := (B.toWeightBasis.coord j).exists_extend
  let R : Xr r →+ (Fin r → ℚ) :=
    { toFun := rat
      map_zero' := by ext; simp [rat]
      map_add' := by intro x y; ext; simp [rat] }
  refine ⟨g.toAddMonoidHom.comp R, ?_⟩
  intro i
  change (g ∘ₗ (V D).subtype) (d.system.root i.val) = _
  rw [hg,B.toWeightBasis.coord_apply,B.toWeightBasis_repr_root]
  simp [Finsupp.single_apply]

theorem split_simple {x y : Xr r} (hx : Pos d B x) (hy : Pos d B y)
    (p : ↥D) (hp : p ∈ B.support) (j : ℕ) (he : x + y = j • p.val.1) :
    (∃ i : ℕ, x = i • p.val.1) ∧ (∃ i : ℕ, y = i • p.val.1) := by
  classical
  let q : ↥B.support := ⟨p,hp⟩
  obtain ⟨f,rfl⟩ := hx
  obtain ⟨g,rfl⟩ := hy
  have hfg (i : ↥B.support) (hi : i ≠ q) : f i = 0 ∧ g i = 0 := by
    obtain ⟨L,hL⟩ := d.coord_exists B i
    have h0 : L p.val.1 = 0 := (hL q).trans (ite_eq_right (Ne.symm hi))
    have h := congrArg L he
    simp only [map_add,map_sum,map_nsmul,h0,hL] at h
    simp [mul_ite,nsmul_eq_mul] at h
    have hh : f i + g i = 0 := by exact_mod_cast h
    omega
  constructor
  · refine ⟨f q,?_⟩
    rw [Finset.sum_eq_single q]
    · intro i _ hi; rw [(hfg i hi).1,zero_smul]
    · simp
  · refine ⟨g q,?_⟩
    rw [Finset.sum_eq_single q]
    · intro i _ hi; rw [(hfg i hi).2,zero_smul]
    · simp

theorem pos_pair {x : Xr r} (hx : Pos d B x) (h0 : x ≠ 0) :
    ∃ p ∈ B.support, 0 < pairing x p.val.2 := by
  obtain ⟨f,hf⟩ := hx
  have hm : x ∈ d.lattice.rootSpan ℤ := by
    rw [hf]
    apply Submodule.sum_mem
    intro i _
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,rfl⟩)
  have hp := d.lattice.rootForm_pos_of_ne_zero hm h0
  by_contra! hn
  apply hp.not_ge
  suffices ∀ i : ↥B.support, d.lattice.RootForm i.val.val.1 x ≤ 0 by
    conv_lhs => arg 1; arg 2; rw [hf]
    simp only [map_sum,map_nsmul,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Finset.sum_nonpos fun i _ => smul_nonpos_of_nonneg_of_nonpos (Nat.zero_le _) (this i)
  intro i
  have h := LinearMap.congr_fun (d.lattice.rootForm_self_smul_coroot i.val) x
  change d.lattice.RootForm i.val.val.1 i.val.val.1 * pairing x i.val.val.2 =
     (2 : ℕ) • d.lattice.RootForm i.val.val.1 x at h
  have hle := mul_nonpos_of_nonneg_of_nonpos (d.lattice.zero_le_rootForm i.val.val.1)
    (hn i.val i.property)
  rw [h, two_smul] at hle
  omega

theorem height_pos :
    ∃ H : Xr r →+ ℤ, ∀ p ∈ B.support, 0 < H p.val.1 := by
  classical
  choose L hL using d.coord_exists B
  let Q : Xr r →+ ℚ := ∑ i, L i
  have hQ (i : ↥B.support) : Q i.val.val.1 = 1 := by
    change (AddMonoidHom.eval i.val.val.1) (∑ j, L j) = (1:ℚ)
    rw [map_sum]
    simp [hL]
  let b : Fin r → Xr r := fun i => Pi.single i 1
  let v := fun i => Q (b i)
  let m := ∏ i, (v i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ => (v i).den_pos)
  have hs (i : Fin r) : ∃ a : ℤ, (a : ℚ) = m * v i := by
    obtain ⟨k,hk⟩ := (show (v i).den ∣ m from Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    refine ⟨(v i).num * k,?_⟩
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
      mul_right_comm,mul_comm ((v i).den : ℚ), Rat.mul_den_eq_num]
  choose a ha using hs
  refine ⟨height a,?_⟩
  intro p hp
  have he : ∑ i, p.val.1 i • b i = p.val.1 := by
    funext j
    simp [b, Finset.sum_apply,Pi.single_apply]
  have hu := congrArg Q he
  have h1 : Q p.val.1 = 1 := hQ ⟨p,hp⟩
  rw [map_sum,h1] at hu
  simp only [map_zsmul] at hu
  simp only [zsmul_eq_mul] at hu
  have h2 : ((height a p.val.1 : ℤ) : ℚ) = (m : ℚ) := by
    change (↑(∑ i, p.val.1 i * a i) : ℚ) = m
    simp only [Int.cast_sum, Int.cast_mul,ha]
    calc
      _ = (m : ℚ) * ∑ i, (p.val.1 i : ℚ) * v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (m : ℚ) := (congrArg ((m : ℚ) * ·) hu).trans (mul_one _)
  have hh : (0 : ℚ) < (height a p.val.1 : ℤ) := h2.symm ▸ (show (0:ℚ) < m by exact_mod_cast hm)
  exact_mod_cast hh

theorem pos_height {H : Xr r →+ ℤ}
    (hH : ∀ p ∈ B.support, 0 < H p.val.1) {x : Xr r} (hx : Pos d B x) :
    0 ≤ H x := by
  obtain ⟨f,rfl⟩ := hx
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_nsmul]
  exact nsmul_nonneg (hH i.val i.property).le _

theorem reflected_eq (p q : ↥D) : d.system.reflectionPerm p q = d.reflect p q := by
  apply d.system.root.injective
  rw [d.system.root_reflectionPerm, d.system.reflection_apply_root, d.system_pair]
  exact d.lift_reflect p q

include d in
theorem neg_mem {a b : Xr r} (hab : (a,b) ∈ D) : (-a,-b) ∈ D := by
  have hp : pairing a b = 2 := d.pair _ hab
  have hq := (pairing_comm _ _).trans hp
  have h := d.refl _ hab _ hab
  change (reflection a b hp a, reflection b a hq b) ∈ D at h
  rwa [reflection_self hp, reflection_self hq] at h

theorem descendAll (root : Xr r → Prop) (Refl : Xr r → Xr r → Prop)
    (hzero : ¬ root 0)
    (hsimple : ∀ p ∈ B.support, root p.val.1 ∧ Refl p.val.1 p.val.2)
    (hcone : ∀ x, root x → Pos d B x ∨ Pos d B (-x))
    (hray : ∀ p ∈ B.support, ∀ j : ℕ, root (j • p.val.1) → j = 1)
    (heq : ∀ x y, pairing x y = 2 → Refl x y → ∀ z, root z → root (reflWeight x y z))
    (a : Xr r) (ha : root a) : ∃ c, (a,c) ∈ D := by
  classical
  obtain ⟨H,hH⟩ := d.height_pos B
  have descent (x : Xr r) (hx : Pos d B x) (hr : root x ∨ root (-x)) :
      ∃ y, (x,y) ∈ D := by
    generalize ht : (H x).toNat = t
    induction t using Nat.strongRecOn generalizing x with
    | ind n ih =>
      have h0 : x ≠ 0 := by rintro rfl; simp [hzero] at hr
      obtain ⟨p,hp,hpos⟩ := d.pos_pair B hx h0
      have hp2 := d.pair _ p.property
      let s := reflection p.val.1 p.val.2 hp2
      have stable (u) (hu : root u) : root (s u) := heq _ _ hp2 (hsimple _ hp).2 _ hu
      have hsr : root (s x) ∨ root (-(s x)) := by
        rcases hr with h|h
        · exact .inl (stable x h)
        · exact .inr (by rw [← map_neg]; exact stable _ h)
      have hsx : Pos d B (s x) ∨ Pos d B (-(s x)) := by
        rcases hsr with h|h
        · exact hcone _ h
        · simpa only [neg_neg] using (hcone _ h).symm
      rcases hsx with hsx|hsx
      · have heqH : H (s x) = H x - pairing x p.val.2 * H p.val.1 := by
          change H (x - pairing x p.val.2 • p.val.1) = _
          rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id]
        have hlt : (H (s x)).toNat < n := by
          have h₁ := d.pos_height B hH hsx
          have h₂ := mul_pos hpos (hH p hp)
          omega
        obtain ⟨y,hy⟩ := ih _ hlt (s x) hsx hsr rfl
        have hz := d.refl _ p.property _ hy
        change (reflWeight p.val.1 p.val.2 (reflWeight p.val.1 p.val.2 x),
          reflWeight p.val.2 p.val.1 y) ∈ D at hz
        rw [reflWeight_sq hp2] at hz
        exact ⟨_,hz⟩
      · let j := (pairing x p.val.2).toNat
        have heqj : x + -(s x) = j • p.val.1 := by
          unfold j
          rw [← Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg hpos.le]
          change x + -(x - pairing x p.val.2 • p.val.1) = _
          abel
        obtain ⟨i,hi⟩ := (d.split_simple B hx hsx _ hp j heqj).1
        have hu : root (i • p.val.1) := by
          rcases hr with h|h
          · exact hi ▸ h
          · rw [hi] at h
            have hv := stable _ h
            rw [map_neg,map_nsmul,show s p.val.1 = -p.val.1 from reflection_self hp2,
              smul_neg,neg_neg] at hv
            exact hv
        rw [hray _ hp i hu,one_smul] at hi
        rw [hi]
        exact ⟨p.val.2,p.property⟩
  have hex : ∃ c, (a,c) ∈ D := by
    rcases hcone _ ha with h|h
    · exact descent a h (.inl ha)
    obtain ⟨c,hc⟩ := descent _ h (.inr (by rwa [neg_neg]))
    exact ⟨-c,by simpa only [neg_neg] using d.neg_mem hc⟩
  exact hex

theorem recognize (root : Xr r → Prop) (Refl : Xr r → Xr r → Prop)
    (hzero : ¬ root 0)
    (hsimple : ∀ p ∈ B.support, root p.val.1 ∧ Refl p.val.1 p.val.2)
    (hcone : ∀ x, root x → Pos d B x ∨ Pos d B (-x))
    (hray : ∀ p ∈ B.support, ∀ j : ℕ, root (j • p.val.1) → j = 1)
    (heq : ∀ x y, pairing x y = 2 → Refl x y → ∀ z, root z → root (reflWeight x y z))
    (hconj : ∀ x y, pairing x y = 2 → Refl x y → ∀ z w, pairing z w = 2 → Refl z w →
      Refl (reflWeight x y z) (reflWeight y x w))
    (huniq : ∀ a b c, pairing a b = 2 → pairing a c = 2 → Refl a b → Refl a c → b = c)
    (a b : Xr r) :
    (a,b) ∈ D ↔ root a ∧ pairing a b = 2 ∧ Refl a b := by
  classical
  let P := fun p : ↥D => root p.val.1 ∧ Refl p.val.1 p.val.2
  have step (i j : ↥D) (hi : P i) (hj : P j) : P (d.system.reflectionPerm j i) := by
    rw [d.reflected_eq]
    exact ⟨heq _ _ (d.pair _ j.property) hj.2 _ hi.1,
      hconj _ _ (d.pair _ j.property) hj.2 _ _ (d.pair _ i.property) hi.2⟩
  have full (i : ↥D) : P i :=
    B.induction_reflect i (p:=P) (fun j hj => step j j hj hj) hsimple
      (fun j k hj hk => step j k hj (hsimple k hk))
  constructor
  · intro h
    exact ⟨(full ⟨_,h⟩).1,d.pair _ h,(full ⟨_,h⟩).2⟩
  rintro ⟨ha,hb,he⟩
  have hex := d.descendAll B root Refl hzero hsimple hcone hray heq a ha
  obtain ⟨c,hc⟩ := hex
  rw [huniq a b c hb (d.pair _ hc) he (full ⟨_,hc⟩).2]
  exact hc

end
end MinWeights.Data

namespace Pivot
noncomputable section
open Orbit4 PinWord MinWeights.Data FL ResearchSupport.Defs.Ramanujan.PinOnlyC3 PinBundle PinnedJet
variable {n r : ℕ} {k I : Type} [Field k]
variable {w : Fin n → Xr r} {P : Xr r → Prop} {a : Xr r}

def Ray (a x : Xr r) := ∃ m : ℕ, x = m • a
structure Positive (P : Xr r → Prop) (w : Fin n → Xr r) (M : Sq k n) : Prop where
  diag : ∀ i, M i i = 1
  off : ∀ i j, i ≠ j → M i j ≠ 0 → P (w i - w j) ∧ w i ≠ w j

structure OrderCone (P : Xr r → Prop) (H : Xr r →+ ℤ) : Prop where
  zero : P 0
  add : ∀ {x y}, P x → P y → P (x+y)
  pos : ∀ {x}, P x → x ≠ 0 → 0 < H x

def TraceRay (w : Fin n → Xr r) (a : Xr r) (M N : Sq k n) :=
  ∀ i j, Ray a (w i - w j) → M i j = N i j

variable {H : Xr r →+ ℤ} {M N M' N' : Sq k n}

theorem Positive.unit : Positive P w (1 : Sq k n) :=
  ⟨fun i => Matrix.one_apply_eq i,fun i j ne hz => (hz (Matrix.one_apply_ne ne)).elim⟩

theorem Positive.entry (hp : Positive P w M) (p : OrderCone P H) {i j} (h : M i j ≠ 0) :
    P (w i - w j) := by
  by_cases e : i = j
  · subst j; rw [sub_self]; exact p.zero
  exact (hp.off _ _ e h).1

theorem Positive.grow (hp : Positive P w M) (p : OrderCone P H) {i j} (h : M i j ≠ 0) :
    i = j ∨ H (w j) < H (w i) := by
  by_cases e : i = j
  · exact Or.inl e
  obtain ⟨h₁,h₂⟩ := hp.off _ _ e h
  have h₃ := p.pos h₁ (sub_ne_zero.mpr h₂)
  rw [map_sub,sub_pos] at h₃
  exact Or.inr h₃

theorem Positive.mul (hM : Positive P w M) (p : OrderCone P H) (hN : Positive P w N) :
    Positive P w (M*N) := by
  constructor
  · intro i
    rw [Matrix.mul_apply,Finset.sum_eq_single i,hM.diag,hN.diag,mul_one]
    · intro j _ ne
      by_contra hh
      obtain ⟨x,y⟩ := mul_ne_zero_iff.mp hh
      exact lt_asymm ((hM.grow p x).resolve_left ne.symm) ((hN.grow p y).resolve_left ne)
    · simp
  · intro i j ne hn
    rw [Matrix.mul_apply] at hn
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp hl
    have hm := p.add (hM.entry p x) (hN.entry p y)
    rw [sub_add_sub_cancel] at hm
    refine ⟨hm,?_⟩
    intro he
    have h1 := hM.grow p x
    have h2 := hN.grow p y
    rw [he] at h1
    rcases h1 with e|h1 <;> rcases h2 with f|h2
    · exact ne (e.trans f)
    · rw [← e,he] at h2; exact lt_irrefl _ h2
    · rw [f] at h1; exact lt_irrefl _ h1
    · exact lt_asymm h1 h2

theorem TraceRay.mul (hm : TraceRay w a M M') (hn : TraceRay w a N N')
    (p : OrderCone P H)
    (face : ∀ x y, P x → P y → Ray a (x+y) → Ray a x ∧ Ray a y)
    (hM : Positive P w M) (hN : Positive P w N)
    (hM' : Positive P w M') (hN' : Positive P w N') :
    TraceRay w a (M*N) (M'*N') := by
  intro i j h
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro l _
  have split (u : P (w i-w l)) (v : P (w l-w j)) :=
    face _ _ u v (by rw [sub_add_sub_cancel]; exact h)
  by_cases b : P (w i-w l) ∧ P (w l-w j)
  · obtain ⟨e,f⟩ := split b.1 b.2
    rw [hm _ _ e,hn _ _ f]
  have aux {Y Z : Sq k n} (hY : Positive P w Y) (hZ : Positive P w Z) :
      Y i l * Z l j = 0 := by
    by_contra e
    obtain ⟨c,d⟩ := mul_ne_zero_iff.mp e
    exact b ⟨hY.entry p c,hZ.entry p d⟩
  rw [aux hM hN,aux hM' hN']

theorem family_ray (p : OrderCone P H)
    (face : ∀ x y, P x → P y → Ray a (x+y) → Ray a x ∧ Ray a y)
    (V : I → k → (Sq k n)ˣ) (U : k → Sq k n)
    (iv : ∀ i t, (V i t)⁻¹ = V i (-t))
    (vp : ∀ i t, Positive P w (V i t).val)
    (up : ∀ t, Positive P w (U t)) (u0 : U 0 = 1)
    (uadd : ∀ s t, U (s+t) = U s * U t)
    (agree : ∀ i s, ∃ t, TraceRay w a (V i s).val (U t))
    (Y : (Sq k n)ˣ) (hy : Y ∈ family V) :
    Positive P w Y.val ∧ ∃ t, TraceRay w a Y.val (U t) := by
  have step (z : (Sq k n)ˣ) (hz : Positive P w z.val ∧ ∃ t, TraceRay w a z.val (U t))
      (i : I) (s : k) :
      Positive P w (z * V i s).val ∧ ∃ t, TraceRay w a (z * V i s).val (U t) := by
    obtain ⟨h1,t,h2⟩ := hz
    obtain ⟨u,h3⟩ := agree i s
    refine ⟨h1.mul p (vp i s),t+u,?_⟩
    rw [uadd]; exact h2.mul h3 p face h1 (vp i s) (up t) (up u)
  refine Subgroup.closure_induction_right (s := values V)
    (p := fun z _ => Positive P w z.val ∧ ∃ t, TraceRay w a z.val (U t))
    ⟨Positive.unit,0,by rw [u0]; intro i j _; rfl⟩ ?_ ?_ hy
  · rintro z y _ ⟨i,s,rfl⟩ h
    exact step z h i s
  · rintro z y _ ⟨i,s,rfl⟩ h
    rw [iv]; exact step z h i (-s)

end
end Pivot

namespace Pivot
noncomputable section
open Orbit4 MvPolynomial PinWord
variable {k A J : Type} [Field k] {X : A → J → k} {x h : J → k}

def JetAt (X : A → J → k) (x h : J → k) (f : A → k) (u v : k) :=
  ∃ p q : MvPolynomial J k, eval x q ≠ 0 ∧
    (∀ a, eval (X a) p = f a * eval (X a) q) ∧
    eval x p = u * eval x q ∧ jet x h p = u * jet x h q + v * eval x q

def Valid (X : A → J → k) (x h : J → k) :=
  ∀ p, (∀ a, eval (X a) p = 0) → eval x p = 0 ∧ jet x h p = 0

variable {f g : A → k} {u v s t : k}

theorem JetAt.const (c : k) : JetAt X x h (fun _ => c) c 0 := by
  refine ⟨C c,C 1,by simp,by simp,by simp,?_⟩
  rw [jet_C, jet_C]; simp

theorem JetAt.coord (j : J) : JetAt X x h (fun a => X a j) (x j) (h j) := by
  refine ⟨MvPolynomial.X j,C 1,by simp,by simp,by simp,?_⟩
  rw [jet_X,jet_C]; simp

theorem JetAt.congr (hf : JetAt X x h f u v) (he : ∀ a, f a = g a) :
    JetAt X x h g u v := funext he ▸ hf

theorem JetAt.eq (hf : JetAt X x h f u v) (hg : JetAt X x h f s t)
    (ok : Valid X x h) : u = s ∧ v = t := by
  obtain ⟨p,q,hq,hp,ep,dp⟩ := hf
  obtain ⟨r,l,hl,hr,er,dr⟩ := hg
  obtain ⟨he,hd⟩ := ok (p*l-r*q) (fun a => by rw [map_sub,map_mul,map_mul,hp,hr]; ring)
  rw [map_sub,map_mul,map_mul,ep,er] at he
  have hne := mul_ne_zero hq hl
  have hus : u = s := mul_right_cancel₀ hne (by linear_combination he)
  subst s
  rw [jet_sub,jet_mul,jet_mul,ep,dp,er,dr] at hd
  exact ⟨rfl,mul_right_cancel₀ hne (by linear_combination hd)⟩

theorem JetAt.mul (hf : JetAt X x h f u v) (hg : JetAt X x h g s t) :
    JetAt X x h (fun a => f a * g a) (u*s) (u*t+v*s) := by
  obtain ⟨p,q,hq,hp,ep,dp⟩ := hf
  obtain ⟨r,l,hl,hr,er,dr⟩ := hg
  refine ⟨p*r,q*l,by rw [map_mul]; exact mul_ne_zero hq hl,?_,?_,?_⟩
  · intro a; rw [map_mul,map_mul,hp,hr]; ring
  · rw [map_mul,map_mul,ep,er]; ring
  · rw [jet_mul,jet_mul,ep,er,dp,dr,map_mul]; ring

theorem JetAt.sub (hf : JetAt X x h f u v) (hg : JetAt X x h g s t) :
    JetAt X x h (fun a => f a - g a) (u-s) (v-t) := by
  obtain ⟨p,q,hq,hp,ep,dp⟩ := hf
  obtain ⟨r,l,hl,hr,er,dr⟩ := hg
  refine ⟨p*l-r*q,q*l,by rw [map_mul]; exact mul_ne_zero hq hl,?_,?_,?_⟩
  · intro a; rw [map_sub,map_mul,map_mul,map_mul,hp,hr]; ring
  · rw [map_sub,map_mul,map_mul,map_mul,ep,er]; ring
  · rw [jet_sub,jet_mul,jet_mul,jet_mul,ep,er,dp,dr,map_mul]; ring

theorem JetAt.cancel (hg : JetAt X x h g s t) (hs : s ≠ 0)
    (hf : JetAt X x h (fun a => f a * g a) 0 v) :
    JetAt X x h f 0 (v/s) := by
  obtain ⟨p,q,hq,hp,ep,dp⟩ := hf
  obtain ⟨r,l,hl,hr,er,dr⟩ := hg
  refine ⟨p*l,q*r,by rw [map_mul,er]; exact mul_ne_zero hq (mul_ne_zero hs hl),?_,?_,?_⟩
  · intro a; rw [map_mul,map_mul,hp,hr]; ring
  · rw [map_mul,ep]; ring
  · rw [jet_mul,ep,dp,map_mul,er]; field_simp; ring

theorem JetAt.inv (hf : JetAt X x h f u v) (hu : u ≠ 0) (hn : ∀ a, f a ≠ 0) :
    JetAt X x h (fun a => (f a)⁻¹) u⁻¹ (-v/u^2) := by
  obtain ⟨p,q,hq,hp,ep,dp⟩ := hf
  refine ⟨q,p,by rw [ep]; exact mul_ne_zero hu hq,?_,?_,?_⟩
  · intro a; rw [hp,inv_mul_cancel_left₀ (hn a)]
  · rw [ep,inv_mul_cancel_left₀ hu]
  · rw [dp,ep]; field_simp; ring

end
end Pivot


namespace Pivot
noncomputable section
open PinWord Finset
variable {k A J : Type} [Field k] {X : A → J → k} {x h : J → k} {n : ℕ}
variable {w : Fin n → ℤ} {L R : A → Arr n k} {D : A → Fin n → k} {g d : Arr n k}

set_option maxHeartbeats 1200000 in
theorem descend (ok : Valid X x h)
    (hl : ∀ a, tri w (L a)) (hr : ∀ a, tri w (R a))
    (hblk : ∀ i j, g i j ≠ 0 → w j = w i)
    (hn : ∀ i, ∃ j, g i j ≠ 0)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, ∀ j, w i ≤ w j → j ∈ S ∨ w i = w j)
    (he : ∀ i ∈ S, ∀ j ∉ S, w i = w j → g i j = 0 ∧ g j i = 0 ∧ d i j = 0 ∧ d j i = 0)
    (hf : ∀ i ∈ S, ∀ j ∈ S, JetAt X x h (fun a => form S (L a) (R a) (D a) i j) (g i j) (d i j))
    (b : Fin n) (hb : b ∈ S) :
    g b b ≠ 0 ∧ JetAt X x h (fun a => D a b) (g b b) (d b b) ∧
    (∀ j, b ≠ j → w b = w j → g b j = 0 ∧ d b j = 0) ∧
    ∀ j, w b < w j →
      JetAt X x h (fun a => L a j b) 0 (d j b / g b b) ∧
      JetAt X x h (fun a => R a j b) 0 (d b j / g b b) := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image w ⟨b,hb⟩
  have hm : least w S i := ⟨hi,hmin⟩
  have hD : JetAt X x h (fun a => D a i) (g i i) (d i i) := by
    refine (hf i hi i hi).congr ?_
    intro a; rw [first_row hm (hl a),(hr a).1,mul_one]
  have hoff (j : Fin n) (hne : i ≠ j) (hw : w i = w j) :
      g i j = 0 ∧ g j i = 0 ∧ d i j = 0 ∧ d j i = 0 := by
    by_cases hj : j ∈ S
    · have r0 : JetAt X x h (fun _ => 0) (g i j) (d i j) := by
        refine (hf i hi j hj).congr ?_
        intro a; rw [first_row hm (hl a),(hr a).2 _ _ hne.symm hw.ge,mul_zero]
      have l0 : JetAt X x h (fun _ => 0) (g j i) (d j i) := by
        refine (hf j hj i hi).congr ?_
        intro a; rw [first_col hm (hr a),(hl a).2 _ _ hne.symm hw.ge,zero_mul]
      obtain ⟨e1,e2⟩ := r0.eq (JetAt.const 0) ok
      obtain ⟨e3,e4⟩ := l0.eq (JetAt.const 0) ok
      exact ⟨e1,e3,e2,e4⟩
    exact he i hi j hj hw
  have nz : g i i ≠ 0 := by
    obtain ⟨j,hj⟩ := hn i
    by_cases hne : i = j
    · rwa [← hne] at hj
    exact (hj (hoff j hne (hblk i j hj).symm).1).elim
  have pieces (j : Fin n) (hj : j ∈ S) (hne : j ≠ i) :
      JetAt X x h (fun a => L a j i) 0 (d j i / g i i) ∧
      JetAt X x h (fun a => R a j i) 0 (d i j / g i i) := by
    have gji : g j i = 0 := by
      by_contra h
      exact h (hoff j hne.symm (hblk _ _ h)).2.1
    have gij : g i j = 0 := by
      by_contra h
      exact h (hoff j hne.symm (hblk _ _ h).symm).1
    constructor
    · apply hD.cancel nz
      rw [← gji]; exact (hf j hj i hi).congr (fun a => first_col hm (hr a) _ _)
    · apply hD.cancel nz
      rw [← gij]
      exact (hf i hi j hj).congr (fun a => by rw [first_row hm (hl a),mul_comm])
  by_cases be : b = i
  · subst b
    refine ⟨nz,hD,fun j ne ew => ⟨(hoff j ne ew).1,(hoff j ne ew).2.2.1⟩,?_⟩
    intro j hj
    exact pieces j ((hs i hi j hj.le).resolve_right hj.ne) (fun he' => hj.ne' (congrArg w he'))
  refine descend ok hl hr hblk hn (S.erase i) ?_ ?_ ?_ b (mem_erase.mpr ⟨be,hb⟩)
  · intro j hj l hle
    obtain ⟨-,hj⟩ := mem_erase.mp hj
    by_cases hli : l = i
    · subst l; exact Or.inr (le_antisymm hle (hmin j hj))
    exact (hs j hj l hle).imp_left (fun h => mem_erase.mpr ⟨hli,h⟩)
  · intro j hj l hl' hw
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    by_cases hli : l = i
    · subst l
      obtain ⟨a,b',c,d'⟩ := hoff j hji.symm hw.symm
      exact ⟨b',a,d',c⟩
    exact he j hj l (fun h => hl' (mem_erase.mpr ⟨hli,h⟩)) hw
  · intro j hj l hl'
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hli,hl'⟩ := mem_erase.mp hl'
    have hpart := (((pieces j hj hji).1.mul hD).mul (pieces l hl' hli).2)
    have hz := (hf j hj l hl').sub hpart
    simp only [zero_mul,mul_zero,add_zero,sub_zero] at hz
    refine hz.congr ?_
    intro a
    have heq : L a j i * D a i * R a l i + form (S.erase i) (L a) (R a) (D a) j l =
        form S (L a) (R a) (D a) j l := Finset.add_sum_erase S (fun c => L a j c * D a c * R a l c) hi
    rw [← heq,add_sub_cancel_left]
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

end
end Pivot

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

open Pivot
variable {A : Matrix (Fin n) (Fin n) ℤ} {a : Xr r}
    {P : Xr r → Prop} {H : Xr r →+ ℤ}

theorem cone (hH : ∀ i ∈ B.support, 0 < H i.val.1) : OrderCone (d.Pos B) H := by
  refine ⟨⟨0,by simp⟩,?_,?_⟩
  · rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g, by simp [add_smul,Finset.sum_add_distrib]⟩
  · rintro _ ⟨f,rfl⟩ hn
    obtain ⟨i,hi,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [map_sum]
    refine Finset.sum_pos' (fun j _ => by
      rw [map_nsmul];exact nsmul_nonneg (hH j.val j.property).le _) ⟨i,hi,?_⟩
    rw [map_nsmul,nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (fun hz => hf (by rw [hz,zero_smul])))
      (hH i.val i.property)

theorem negCone (c : OrderCone P H) : OrderCone (fun x => P (-x)) (-H) := by
  refine ⟨by simpa using c.zero,?_,?_⟩
  · intro x y hx hy; simpa only [neg_add] using c.add hx hy
  · intro x hx hn
    simpa using c.pos hx (neg_ne_zero.mpr hn)

theorem basic (i : B.support) : d.Pos B (xp B i) := by
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  simp [ite_smul,xp]

theorem nPos (c : OrderCone P H) (h : P a) (m : ℕ) : P (m • a) := by
  induction m with
  | zero => simpa using c.zero
  | succ m ih => rw [succ_nsmul]; exact c.add ih h

theorem onRay (hs : support w a A) (z : K) (i j : Fin n)
    (hn : curve K A z i j ≠ (1 : Sq K n) i j) :
    ∃ m : ℕ, 0 < m ∧ w i - w j = m • a := by
  by_contra hn'
  have hz (m : ℕ) (hm : 0 < m) : divTerm K A m i j = 0 := by
    by_contra h'
    exact hn' ⟨m,hm,by simpa only [natCast_zsmul] using support_term K hs m _ _ h'⟩
  simp [curve,hz 1 (by decide),hz 2 (by decide),hz 3 (by decide)] at hn

theorem positive (c : OrderCone P H) (ha : P a) (h : a ≠ 0)
    (hs : support w a A) (x : K) : Pivot.Positive P w (curve K A x) := by
  have aux (i j : Fin n) (hn : curve K A x i j ≠ (1 : Sq K n) i j) :
      P (w i - w j) ∧ w i ≠ w j := by
    obtain ⟨m,hm,he⟩ := onRay hs x i j hn
    refine ⟨he.symm ▸ nPos c ha m,?_⟩
    intro e
    have h0 : 0 < H (m • a) := by
      rw [map_nsmul,nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hm) (c.pos ha h)
    rw [← he,e,sub_self,map_zero] at h0
    exact lt_irrefl _ h0
  refine ⟨fun i => ?_,fun i j ne hn => aux i j (by rwa [Matrix.one_apply_ne ne])⟩
  rw [← Matrix.one_apply_eq (α:=K) i]
  exact by_contra fun hn => (aux i i hn).2 rfl

theorem fampos {J : Type} (c : OrderCone P H) {F : J → K → MatGroup n K}
    (hi : ∀ i t, (F i t)⁻¹ = F i (-t)) (hp : ∀ i x, Pivot.Positive P w (F i x).val)
    (g) (hg : g ∈ family F) : Pivot.Positive P w g.val := by
  refine Subgroup.closure_induction_right (s:=values F) (p:=fun g _ => Pivot.Positive P w g.val)
    Pivot.Positive.unit ?_ ?_ hg
  · rintro z _ _ ⟨i,x,rfl⟩ hz
    exact hz.mul c (hp i x)
  · rintro z _ _ ⟨i,x,rfl⟩ hz
    rw [hi]
    exact hz.mul c (hp i _)

theorem basic_ne (i : B.support) : xp B i ≠ 0 := by
  have h : pairing (xp B i) (yp B i) = 2 := d.pair _ i.val.property
  intro hz
  simp [hz,pairing] at h

theorem up_pos (c : OrderCone (d.Pos B) H) (i : B.support) (z : K) :
    Pivot.Positive (d.Pos B) p.w (U K p i z).val :=
  positive c (basic i) (basic_ne i) (p.rank i).plus z

theorem dn_pos (c : OrderCone (d.Pos B) H) (i : B.support) (z : K) :
    Pivot.Positive (fun x => d.Pos B (-x)) p.w (Vn K p i z).val :=
  positive (negCone c) (by simpa using basic i) (neg_ne_zero.mpr (basic_ne i)) (p.rank i).minus z

theorem proj_up (c : OrderCone (d.Pos B) H) (i : B.support)
    (g) (hg : g ∈ family (U K p)) :
    ∃ t : K, TraceRay p.w (xp B i) g.val (curve K (p.up i) t) := by
  refine (family_ray (a:=xp B i) c ?_ (U K p) (curve K (p.up i)) (fun j x => cu_inv K _ x)
    (up_pos p c) (up_pos p c i) (curve_zero K _) (curve_add K (p.rank i).pos) ?_ g hg).2
  · rintro x y hx hy ⟨m,hm⟩
    exact d.split_simple B hx hy _ i.property m hm
  · intro j s
    by_cases e : j = i
    · subst j; exact ⟨s,fun _ _ _ => rfl⟩
    refine ⟨0,?_⟩
    rw [curve_zero]
    rintro x y ⟨m,hm⟩
    by_contra hn
    obtain ⟨l,hl,he⟩ := onRay (p.rank j).plus s x y hn
    obtain ⟨L,hL⟩ := d.coord_exists B j
    have h := congrArg L (he.symm.trans hm)
    rw [map_nsmul,map_nsmul] at h
    simp [xp,hL,Ne.symm e] at h
    omega

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

open Pivot
abbrev Test (K : Type) [Field K] (p : Packet B (Fin n)) :=
  ↥(family (Vn K p)) × SplitPoints r K × ↥(family (U K p))
def coords (a : Test K p) := entriesInv (a.1.val * tau K p.w a.2.1 * a.2.2.val)
def grade (H : Xr r →+ ℤ) (i : Fin n) := -H (p.w i)
def coeff (i : Fin n) (a : Test K p) : K := (PinMatrix.ev a.2.1 (p.w i)).val
def low (i j : Fin n) (a : Test K p) := a.1.val.val i j
def high (i j : Fin n) (a : Test K p) := a.2.2.val.val i j

variable {g : MatGroup n K} {Y : Sq K n} {H : Xr r →+ ℤ}

theorem test_valid [IsAlgClosed K] (hg : g ∈ group K p) (v : MatrixSlot n → K)
    (ht : ∀ f : Reg n K, (∀ x ∈ group K p, PinDense.ev f x = 0) →
      jet (entriesInv g) v f = 0) : Valid (coords p) (entriesInv g) v := by
  intro f hf
  have hh : ∀ x ∈ group K p, PinDense.ev f x = 0 := by
    apply word_dense p
    rintro _ ⟨l,hl,_,⟨t,rfl⟩,u,hu,rfl⟩
    exact hf (⟨l,hl⟩,t,⟨u,hu⟩)
  exact ⟨hh _ hg,ht f hh⟩

theorem lower (c : OrderCone (d.Pos B) H) (a : Test K p) :
    Pivot.Positive (fun x => d.Pos B (-x)) p.w a.1.val.val :=
  fampos (negCone c) (F:=Vn K p) (fun _ _ => cu_inv _ _ _) (dn_pos p c) _ a.1.property

theorem upper (c : OrderCone (d.Pos B) H) (a : Test K p) :
    Pivot.Positive (d.Pos B) p.w a.2.2.val.val :=
  fampos c (F:=U K p) (fun _ _ => cu_inv _ _ _) (up_pos p c) _ a.2.2.property

theorem pivot (c : OrderCone (d.Pos B) H) (v : MatrixSlot n → K)
    (ok : Valid (coords p) (entriesInv g) v) (hv : ∀ i j, v (true,i,j) = Y i j)
    (hblk : ∀ i j, g.val i j ≠ 0 → grade p H j = grade p H i) (b : Fin n) :
    g.val b b ≠ 0 ∧ JetAt (coords p) (entriesInv g) v (coeff p b) (g.val b b) (Y b b) ∧
    (∀ j, b ≠ j → grade p H b = grade p H j → g.val b j = 0 ∧ Y b j = 0) ∧
    ∀ j, grade p H b < grade p H j →
      JetAt (coords p) (entriesInv g) v (low p j b) 0 (Y j b / g.val b b) ∧
      JetAt (coords p) (entriesInv g) v (high p b j) 0 (Y b j / g.val b b) := by
  refine Pivot.descend (L:=fun a i j => low p i j a) (R:=fun a i j => high p j i a)
    (D:=fun a i => coeff p i a) (g:=fun i j => g.val i j) (d:=fun i j => Y i j)
    ok ?_ ?_ hblk ?_ Finset.univ (by simp) (by simp) ?_ b (Finset.mem_univ b)
  · intro a
    refine ⟨(lower p c a).diag,?_⟩
    intro i j ne hle
    by_contra hn
    exact (not_lt_of_ge hle) (((lower p c a).grow (negCone c) hn).resolve_left ne)
  · intro a
    refine ⟨(upper p c a).diag,?_⟩
    intro i j ne hle
    by_contra hn
    have hlt := ((upper p c a).grow c hn).resolve_left (Ne.symm ne)
    exact (not_lt_of_ge hle) (neg_lt_neg hlt)
  · intro i
    by_contra! hz
    have he := congrArg (fun M : Sq K n => M i i) g.val_inv
    simp [Matrix.mul_apply,hz] at he
  · intro i _ j _
    have hj := JetAt.coord (X:=coords p) (x:=entriesInv g) (h:=v) (true,i,j)
    rw [hv] at hj
    apply hj.congr
    intro a
    change ((a.1.val.val * (tau K p.w a.2.1).val) * a.2.2.val.val) i j = _
    simp only [form,Matrix.mul_apply,tau_val,PinMatrix.T,Matrix.diagonal_apply,low,high,coeff]
    simp

end
end MinWeights.Data

namespace Pivot
noncomputable section
variable {A J k : Type} [Field k] {X : A → J → k} {x h : J → k}
def UnitRead (X : A → J → k) (x h : J → k) (f : A → kˣ) (u : kˣ) :=
  JetAt X x h (fun a => (f a).val) (u:k) 0
variable {f g : A → kˣ} {u v : kˣ}
theorem UnitRead.zp (h1 : UnitRead X x h f u) (i : ℤ) :
    UnitRead X x h (fun a => f a ^ i) (u ^ i) := by
  have nat (m : ℕ) : UnitRead X x h (fun a => f a ^ m) (u ^ m) := by
    induction m with
    | zero => simpa [UnitRead] using (JetAt.const (X:=X) (x:=x) (h:=h) 1)
    | succ m ih =>
      unfold UnitRead at *
      simpa only [pow_succ,Units.val_mul,zero_mul,mul_zero,add_zero] using ih.mul h1
  cases i with
  | ofNat i => simpa using nat i
  | negSucc i =>
    have hn := nat (i+1)
    unfold UnitRead at *
    simpa [zpow_negSucc] using hn.inv (Units.ne_zero _) (fun _ => Units.ne_zero _)

theorem unitProd {ι : Type} (s : Finset ι) (f : A → ι → kˣ) (u : ι → kˣ)
    (hr : ∀ i, UnitRead X x h (fun a => f a i) (u i)) :
    UnitRead X x h (fun a => ∏ i ∈ s, f a i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [UnitRead] using (JetAt.const (X:=X) (x:=x) (h:=h) 1)
  | @insert i s hi ih =>
    unfold UnitRead at *
    simpa only [Finset.prod_insert hi,Units.val_mul,zero_mul,mul_zero,add_zero] using (hr i).mul ih
end
end Pivot

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

open Pivot
variable [IsAlgClosed K]

theorem center (hs : Submodule.span ℤ (Set.range p.w) = ⊤)
    (g : MatGroup n K) (hg : g ∈ group K p)
    (comm : ∀ t : SplitPoints r K, Commute g.val (PinMatrix.T p.w t)) :
    ∃ t : SplitPoints r K, g.val = PinMatrix.T p.w t := by
  obtain ⟨H,hH⟩ := d.height_pos B
  have hblk (i j) (hne : g.val i j ≠ 0) : p.w j = p.w i := by
    apply PinMatrix.ev_inj (k:=K)
    intro t
    have he := congrArg (fun M : Sq K n => M i j) (comm t).eq
    simp only [PinMatrix.T,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
    exact Units.ext (mul_left_cancel₀ hne (he.trans (mul_comm _ _)))
  have ok := test_valid p hg 0 (fun f _ => jet_zero_dir _ f)
  have piv (i : Fin n) := pivot p (Y:=0) (cone hH) 0 ok (fun _ _ => rfl)
    (fun i j h => congrArg (fun u => -H u) (hblk i j h)) i
  let z (i : Fin n) := Units.mk0 (g.val i i) (piv i).1
  let Read := UnitRead (coords p) (entriesInv g) 0
  have hz (i : Fin n) : Read (fun a => PinMatrix.ev a.2.1 (p.w i)) (z i) := (piv i).2.1
  have he (x : Xr r) : ∃ t, Read (fun a => PinMatrix.ev a.2.1 x) t := by
    obtain ⟨e,he⟩ := span_formula hs x
    rw [show x = fun j => ∑ i, e i * p.w i j from funext he]
    simp_rw [PinMatrix.ev_prod_lemma]
    exact ⟨_,unitProd Finset.univ _ (fun i => z i ^ e i) (fun i => (hz i).zp _)⟩
  have hj (j : Fin r) : ∃ t, Read (fun a => a.2.1 j) t := by
    simpa [PinMatrix.ev] using he (fun i => if i = j then 1 else 0)
  choose t ht using hj
  refine ⟨t,?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    have h2 : Read (fun a => PinMatrix.ev a.2.1 (p.w i)) (PinMatrix.ev t (p.w i)) :=
      unitProd Finset.univ (fun (a : Test K p) j => a.2.1 j ^ p.w i j) (fun j => t j ^ p.w i j) (fun j => (ht j).zp _)
    rw [PinMatrix.T,Matrix.diagonal_apply_eq]
    exact (JetAt.eq (hz i) h2 ok).1
  · rw [PinMatrix.T,Matrix.diagonal_apply_ne _ hij]
    by_contra hn
    exact hn ((piv i).2.2.1 j hij (by unfold grade;rw [hblk i j hn])).1

theorem chart (hs : Submodule.span ℤ (Set.range p.w) = ⊤) :
    ∃ T : TorusChart r (group K p), T.t = tau K p.w := by
  obtain ⟨τ,he,hin,hi,hr,hinv,hm⟩ := PinMatrix.torus_entry (group K p) p.w
    (span_formula hs) (fun t => ⟨_,tin p ⟨t,rfl⟩,rfl⟩) (center p hs)
  exact ⟨⟨τ,hin,hi,hr,hinv,hm⟩,MonoidHom.ext fun t => Units.ext (he t)⟩
end
end MinWeights.Data

namespace Pivot
noncomputable section
variable {A J k : Type} [Field k] {X : A → J → k} {x h : J → k}
variable {f g : A → k} {u v : k}
theorem JetAt.plus (a : JetAt X x h f 0 u) (b : JetAt X x h g 0 v) :
    JetAt X x h (fun z => f z + g z) 0 (u+v) := by
  simpa using a.sub ((JetAt.const 0).sub b)

theorem JetAt.scale (a : JetAt X x h f 0 u) (b : k) :
    JetAt X x h (fun z => f z * b) 0 (u*b) := by
  simpa using a.mul (JetAt.const b)
end
end Pivot

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

open Pivot
variable {H : Xr r →+ ℤ} {Y : Sq K n}
variable [IsAlgClosed K]

theorem orient (c : OrderCone (d.Pos B) H) (hy : Y ∈ FL.tangent (group K p)) :
    (∀ i j, i ≠ j → grade p H i = grade p H j → Y i j = 0) ∧
    ∀ i j, grade p H i < grade p H j →
      JetAt (coords p) (Orbit4.base K n) (dir Y) (low p j i) 0 (Y j i) ∧
      JetAt (coords p) (Orbit4.base K n) (dir Y) (high p i j) 0 (Y i j) := by
  have ok := test_valid p (group K p).one_mem (dir Y) ((PinLines.tangent_bridge _ _).mpr hy)
  have hh (i j) (h : (1 : MatGroup n K).val i j ≠ 0) : grade p H j = grade p H i := by
    by_cases he : i = j
    · subst j; rfl
    exact (h (Matrix.one_apply_ne he)).elim
  have z (i) := pivot p (Y:=Y) c _ ok (fun _ _ => rfl) hh i
  refine ⟨fun i j hn he => ((z i).2.2.1 j hn he).2,fun i j h => ?_⟩
  simpa only [Units.val_one,Matrix.one_apply_eq,div_one] using! (z i).2.2.2 j h

theorem tangent_cone (c : OrderCone (d.Pos B) H)
    (hy : Y ∈ FL.tangent (group K p)) (i j : Fin n) (he : i ≠ j) (hne : Y i j ≠ 0) :
    d.Pos B (p.w i - p.w j) ∨ d.Pos B (-(p.w i - p.w j)) := by
  have ok := test_valid p (group K p).one_mem (dir Y) ((PinLines.tangent_bridge _ _).mpr hy)
  obtain ⟨hz,hp⟩ := orient p c hy
  rcases lt_trichotomy (grade p H i) (grade p H j) with h|h|h
  · left
    by_contra hn
    apply hne
    exact ((hp i j h).2.eq ((JetAt.const 0).congr (fun a => by
      symm; by_contra h; exact hn ((upper p c a).entry c h))) ok).2
  · exact (hne (hz i j he h)).elim
  · right
    by_contra hn
    apply hne
    exact ((hp j i h).1.eq ((JetAt.const 0).congr (fun a => by
      symm; by_contra h; exact hn ((lower p c a).entry (negCone c) h))) ok).2


theorem entry_one (s : B.support) (i j : Fin n) (he : p.w i - p.w j = xp B s) (x : K) :
    curve K (p.up s) x i j = x * divTerm K (p.up s) 1 i j := by
  have hn : i ≠ j := by
    intro h; rw [h,sub_self] at he; exact basic_ne s he.symm
  have hz (m : ℕ) (hm : 1 < m) : divTerm K (p.up s) m i j = 0 := by
    by_contra h
    obtain ⟨L,hL⟩ := d.coord_exists B s
    have hh := congrArg L (he.symm.trans (support_term K (p.rank s).plus m i j h))
    rw [map_zsmul] at hh
    simp [xp,hL] at hh
    norm_cast at hh
    omega
  simp [curve,hz 2 (by decide),hz 3 (by decide),Matrix.one_apply_ne hn]

theorem ray_deriv (c : OrderCone (d.Pos B) H) (s : B.support)
    (hs : seen p s) (hy : Y ∈ FL.tangent (group K p)) :
    ∃ z : K, ∀ i j, ∀ m : ℕ, 0 < m → p.w i - p.w j = m • xp B s →
    Y i j = z * divTerm K (p.up s) 1 i j := by
  have ok := test_valid p (group K p).one_mem (dir Y) ((PinLines.tangent_bridge _ _).mpr hy)
  choose f hf using fun a : Test K p => proj_up p c s _ a.2.2.property
  have read (i j) (m : ℕ) (hm : 0 < m) (he : p.w i - p.w j = m • xp B s) :
      JetAt (coords p) (Orbit4.base K n) (dir Y)
        (fun a => curve K (p.up s) (f a) i j) 0 (Y i j) := by
    have ht : 0 < H (p.w i - p.w j) := by
      rw [he,map_nsmul,nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hm) (c.pos (basic s) (basic_ne s))
    rw [map_sub] at ht
    exact ((orient p c hy).2 i j (by unfold grade; omega)).2.congr
      (fun a => hf a i j ⟨m,he⟩)
  have hn : divTerm K (p.up s) 1 ≠ 0 := by rw [first];exact (hs K).1
  obtain ⟨u,v,hu⟩ : ∃ u v, divTerm K (p.up s) 1 u v ≠ 0 := by
    by_contra! h;exact hn (Matrix.ext h)
  have he : p.w u - p.w v = xp B s := by simpa using support_term K (p.rank s).plus 1 u v hu
  let z := Y u v / divTerm K (p.up s) 1 u v
  have hread : JetAt (coords p) (Orbit4.base K n) (dir Y) f 0 z :=
    (JetAt.const _).cancel hu ((read u v 1 one_pos (by simpa using he)).congr (fun a => entry_one p s u v he (f a)))
  refine ⟨z,?_⟩
  intro i j m hm he'
  have hne : i ≠ j := by
    intro h
    have ht : 0 < H (p.w i - p.w j) := by
      rw [he',map_nsmul,nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hm) (c.pos (basic s) (basic_ne s))
    simp [h] at ht
  have h2 := hread.mul hread
  simp only [zero_mul,mul_zero,add_zero] at h2
  have h3 := h2.mul hread
  simp only [zero_mul,mul_zero,add_zero] at h3
  have sum := ((hread.scale (divTerm K (p.up s) 1 i j)).plus
    (h2.scale (divTerm K (p.up s) 2 i j))).plus (h3.scale (divTerm K (p.up s) 3 i j))
  simp only [zero_mul,add_zero] at sum
  exact ((read i j m hm he').eq (sum.congr (fun a => by
    simp [curve,Matrix.one_apply_ne hne,pow_succ])) ok).2

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

variable {G : Subgroup (MatGroup n K)} {T : TorusChart r G} {a b x y : Xr r}

def Carries (T : TorusChart r G) (x y : Xr r) :=
  ∃ g ∈ G, ∀ Y : Sq K n, weight T x Y → weight T y (g.val * Y * (g⁻¹).val)

theorem identityCarry (T : TorusChart r G) (x : Xr r) : Carries T x x :=
  ⟨1,G.one_mem,fun Y h => by simpa⟩

theorem multiplyCarry {z : Xr r} (hx : Carries T x y) (hy : Carries T y z) : Carries T x z := by
  obtain ⟨g,hg,he⟩ := hx
  obtain ⟨l,hl,hf⟩ := hy
  exact ⟨l*g,G.mul_mem hl hg,fun Y h => by
    simpa only [mul_inv_rev,Units.val_mul,mul_assoc] using hf _ (he Y h)⟩

theorem reflCarry (h : CorootOf T a b) (x : Xr r) : Carries T x (reflWeight a b x) := by
  obtain ⟨_,g,hg,he⟩ := h
  refine ⟨g⁻¹,G.inv_mem hg,?_⟩
  intro Y hY t
  let s := t * coEval b (wtEval a t)⁻¹
  have e : g * T.t t * g⁻¹ = T.t s := he t
  have el : (T.t t).val * (g⁻¹).val = (g⁻¹).val * (T.t s).val :=
    congrArg Units.val (show T.t t * g⁻¹ = g⁻¹ * T.t s by rw [← e];group)
  have er : g.val * ((T.t t)⁻¹).val = ((T.t s)⁻¹).val * g.val :=
    congrArg Units.val (show g * (T.t t)⁻¹ = (T.t s)⁻¹ * g by rw [← e];group)
  have hc : ST.ev (reflWeight a b x) t = ST.ev x s := congrArg Units.val (wt_reflect a b x t)
  rw [inv_inv,hc,← mul_assoc,← mul_assoc,el,mul_assoc _ g.val,er]
  simp only [mul_assoc] at *
  rw [← mul_assoc Y,← mul_assoc (T.t s).val,← mul_assoc (T.t s).val,hY s,
    smul_mul_assoc,mul_smul_comm]

theorem reflOccurs (h : CorootOf T a b) (h1 : occurs T G x) : occurs T G (reflWeight a b x) := by
  obtain ⟨Y,hy,hn,hw⟩ := h1
  obtain ⟨g,hg,he⟩ := reflCarry h x
  refine ⟨_,tangent_conj g (fun z hz => G.mul_mem (G.mul_mem hg hz) (G.inv_mem hg)) hy,?_,he Y hw⟩
  intro hz
  apply hn
  have e := congrArg (fun A : Sq K n => (g⁻¹).val * A * g.val) hz
  change g.inv * (g.val * Y * g.inv) * g.val = g.inv * 0 * g.val at e
  rwa [← mul_assoc,← mul_assoc,g.inv_val,one_mul,mul_assoc,g.inv_val,mul_one,mul_zero,zero_mul] at e

variable [IsAlgClosed K] {T' : TorusChart r (group K p)}

theorem simple_coroot (ht : T'.t = tau K p.w) (i : B.support) :
    CorootOf T' (xp B i) (yp B i) := by
  have hT : ∀ t, (T'.t t).val = tor p.w t := fun t => by rw [ht];rfl
  rw [coroot_bridge hT]
  let g := U K p i 1 * Vn K p i (-1) * U K p i 1
  have hg := (group K p).mul_mem ((group K p).mul_mem
    (pos_in p i (1:K)) (neg_in p i (-1))) (pos_in p i 1)
  refine ⟨(p.rank i).pair,g,hg,?_⟩
  intro t
  suffices g.val * tor p.w t = tor p.w (PinMatrix.twist t (xp B i) (yp B i)) * g.val by
    rw [this,mul_assoc,g.val_inv,mul_one]
  ext j l
  change (g.val * PinMatrix.T p.w t) j l =
    (PinMatrix.T p.w (PinMatrix.twist t (xp B i) (yp B i)) * g.val) j l
  rw [PinMatrix.T,PinMatrix.T,Matrix.mul_diagonal,Matrix.diagonal_mul,PinMatrix.ev_twist]
  by_cases h : g.val j l = 0
  · simp [h]
  have he : p.w j = reflWeight (xp B i) (yp B i) (p.w l) :=
    (p.rank i).weyl_weight K _ _ h
  change _ = (PinMatrix.ev t (reflWeight (xp B i) (yp B i) (p.w j))).val * _
  rw [he,reflWeight_sq (p.rank i).pair,mul_comm]

theorem transport (ht : T'.t = tau K p.w) (j : ↥D) :
    ∃ i : B.support, Carries T' j.val.1 (xp B i) := by
  let P := fun j : ↥D => CorootOf T' j.val.1 j.val.2 ∧ ∃ i : B.support, Carries T' j.val.1 (xp B i)
  have step (i l : ↥D) (hi : P i) (hl : P l) : P (d.system.reflectionPerm l i) := by
    rw [d.reflected_eq]
    obtain ⟨k,hk⟩ := hi.2
    refine ⟨closed_coroot hl.1 hi.1,k,multiplyCarry ?_ hk⟩
    have hh := reflCarry hl.1 (reflWeight l.val.1 l.val.2 i.val.1)
    rw [reflWeight_sq hl.1.1] at hh
    exact hh
  have si (i : ↥D) (hi : i ∈ B.support) : P i :=
    ⟨simple_coroot p ht ⟨i,hi⟩,⟨i,hi⟩,identityCarry _ _⟩
  exact (B.induction_reflect j (p:=P) (fun i hi => step i i hi hi) si
    (fun i l hi hl => step i l hi (si l hl))).2

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

variable [IsAlgClosed K] {T : TorusChart r (group K p)} {a b : Xr r}
variable (ht : T.t = tau K p.w) (hn : ∀ i, seen p i)

include ht in
theorem supports {Y : Sq K n} (hw : weight T a Y) (i j) (h : Y i j ≠ 0) : p.w i - p.w j = a :=
  (PinMatrix.weight_iff T.t (show ∀ t, (T.t t).val = PinMatrix.T p.w t by
    intro t;rw [ht];rfl) a Y).mpr hw i j h

include ht in
theorem hasPos (ha : a ≠ 0) (ho : occurs T (group K p) a) : d.Pos B a ∨ d.Pos B (-a) := by
  obtain ⟨H,hH⟩ := d.height_pos B
  obtain ⟨Y,hy,hy',hw⟩ := ho
  obtain ⟨i,j,h⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h; exact hy' (Matrix.ext h)
  have he := supports p ht hw _ _ h
  have hij : i ≠ j := by intro h;rw [h,sub_self] at he;exact ha he.symm
  rw [← he]
  exact tangent_cone p (cone hH) hy i j hij h

include ht hn in
theorem simple_ray (i : B.support) (m : ℕ) (hm : 0 < m)
    (ho : occurs T (group K p) (m • xp B i)) : m = 1 := by
  obtain ⟨Y,hy,hy',hw⟩ := ho
  obtain ⟨u,v,h⟩ : ∃ u v, Y u v ≠ 0 := by
    by_contra! h; exact hy' (Matrix.ext h)
  obtain ⟨H,hH⟩ := d.height_pos B
  obtain ⟨z,hz⟩ := ray_deriv p (cone hH) i (hn i) hy
  have he := supports p ht hw _ _ h
  have ht' : divTerm K (p.up i) 1 u v ≠ 0 := (mul_ne_zero_iff.mp ((hz _ _ _ hm he) ▸ h)).2
  have e : p.w u - p.w v = xp B i := by simpa using support_term K (p.rank i).plus 1 u v ht'
  obtain ⟨L,hL⟩ := d.coord_exists B i
  have hh := congrArg L (he.symm.trans e)
  rw [map_nsmul] at hh
  simp [xp,hL] at hh
  exact_mod_cast hh

include ht hn in
theorem rigid (i : B.support) (hx : a ∈ posRay (xp B i))
    (ho : occurs T (group K p) a) : a = xp B i := by
  have ha : a ≠ 0 := by rintro rfl;exact posRay_zero (basic_ne i) hx
  obtain ⟨u,v,hu,hv,h⟩ := hx
  have hpos : d.Pos B a := by
    rcases hasPos p ht ha ho with he|he
    · exact he
    obtain ⟨H,hH⟩ := d.height_pos B
    have hh := congrArg H h
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at hh
    have h1 : 0 < H (xp B i) := hH i.val i.property
    have h2 := d.pos_height B hH he
    rw [map_neg] at h2
    exact False.elim ((not_le.mpr (mul_pos (show 0 < (u:ℤ) by omega) h1)) (hh.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))))
  obtain ⟨H,hH⟩ := d.height_pos B
  have eq : a + (v-1) • a = u • xp B i := by
    rw [h,← succ_nsmul',Nat.sub_add_cancel hv]
  obtain ⟨m,hm⟩ := (d.split_simple B hpos (nPos (cone hH) hpos (v-1)) _ i.property u eq).1
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun h => ha (by simpa [h] using hm))
  rw [hm] at ho
  rw [simple_ray p ht hn _ m hm' ho,one_smul] at hm
  exact hm

include ht hn in
theorem line (i : B.support) (Y Z : Sq K n) (hy : Y ≠ 0)
    (hY : Y ∈ FL.tangent (group K p)) (hwy : weight T (xp B i) Y)
    (hZ : Z ∈ FL.tangent (group K p)) (hwz : weight T (xp B i) Z) :
    ∃ z : K, Z = z • Y := by
  obtain ⟨H,hH⟩ := d.height_pos B
  have prop (A : Sq K n) (ha : A ∈ FL.tangent (group K p)) (hw : weight T (xp B i) A) :
      ∃ z : K, A = z • divTerm K (p.up i) 1 := by
    obtain ⟨z,hz⟩ := ray_deriv p (cone hH) i (hn i) ha
    refine ⟨z,?_⟩
    ext u v
    by_cases he : p.w u - p.w v = xp B i
    · exact hz _ _ 1 one_pos (by simpa using he)
    have h0 : A u v = 0 := Classical.byContradiction fun h => he (supports p ht hw u v h)
    have h1 : divTerm K (p.up i) 1 u v = 0 := Classical.byContradiction fun h =>
      he (by simpa using support_term K (p.rank i).plus 1 u v h)
    simp [h0,h1]
  obtain ⟨y,ey⟩ := prop Y hY hwy
  obtain ⟨z,ez⟩ := prop Z hZ hwz
  have hne : y ≠ 0 := by rintro rfl;exact hy (by simpa using ey)
  exact ⟨z/y,by rw [ey,smul_smul,div_mul_cancel₀ _ hne,ez]⟩

include ht hn in
theorem actual (hs : Submodule.span ℤ (Set.range p.w) = ⊤) (a b : Xr r) :
    (a,b) ∈ D ↔ (a ≠ 0 ∧ occurs T (group K p) a) ∧ CorootOf T a b := by
  have hT : ∀ t, (T.t t).val = tor p.w t := by intro t;rw [ht];rfl
  let root := fun x => x ≠ 0 ∧ occurs T (group K p) x
  have he := d.recognize B root (CorootOf T) (by simp [root])
    (by
      intro j hj
      let i : B.support := ⟨j,hj⟩
      have hp := pos_pinned (p.rank i).pos (p.rank i).plus ((hn i K).1) (pos_in p i)
      obtain ⟨h0,h1,h2⟩ := (PinLines.pin_iff hT).mp hp
      exact ⟨⟨basic_ne i,_,h1,h0,h2⟩,simple_coroot p ht i⟩)
    (fun _ hx => hasPos p ht hx.1 hx.2)
    (fun j hj m h => simple_ray p ht hn ⟨j,hj⟩ m
      (Nat.pos_of_ne_zero (fun hm => h.1 (by simp [hm]))) h.2)
    (fun x y hxy hh z hz => ⟨(FL.reflection x y hxy).map_ne_zero_iff.mpr hz.1,reflOccurs hh hz.2⟩)
    (fun _ _ _ h _ _ _ h' => closed_coroot h h')
    (by
      intro x y z hy hz h1 h2
      obtain ⟨_,g,_,hg⟩ := (coroot_bridge hT).mp h1
      obtain ⟨_,f,_,hf⟩ := (coroot_bridge hT).mp h2
      exact PinMatrix.coroot_unique (span_formula hs) hy hz g f hg hf) a b
  exact he.trans (and_congr_right fun _ => ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩)

include ht hn in
theorem any_root (a : Xr r) (ha : a ≠ 0) (ho : occurs T (group K p) a) :
    ∃ c, (a,c) ∈ D := by
  have hT : ∀ t, (T.t t).val = tor p.w t := by intro t;rw [ht];rfl
  let root := fun x => x ≠ 0 ∧ occurs T (group K p) x
  exact d.descendAll B root (CorootOf T) (by simp [root])
    (by
      intro j hj
      let i : B.support := ⟨j,hj⟩
      have hp := pos_pinned (p.rank i).pos (p.rank i).plus ((hn i K).1) (pos_in p i)
      obtain ⟨h0,h1,h2⟩ := (PinLines.pin_iff hT).mp hp
      exact ⟨⟨basic_ne i,_,h1,h0,h2⟩,simple_coroot p ht i⟩)
    (fun _ hx => hasPos p ht hx.1 hx.2)
    (fun j hj m h => simple_ray p ht hn ⟨j,hj⟩ m
      (Nat.pos_of_ne_zero (fun hm => h.1 (by simp [hm]))) h.2)
    (fun x y hxy hh z hz => ⟨(FL.reflection x y hxy).map_ne_zero_iff.mpr hz.1,reflOccurs hh hz.2⟩)
    a ⟨ha,ho⟩

end
end MinWeights.Data

/- The regular-coordinate formulas are the ones used in the paired graph kernel.
   Here the image of the full commutator family is used in place of a fiber. -/
namespace PinUnip
noncomputable section
open Orbit4 PinnedJet PinBundle PinDense FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open MvPolynomial
variable {K : Type} [Field K] {n r : ℕ} {G N : Subgroup (MatGroup n K)}

def conjCoords (u : MatGroup n K) (a : MatrixSlot n) : Reg n K :=
  ∑ l, (∑ j, X (true,a.2.1,j) * MvPolynomial.C (entriesInv u (a.1,j,l))) *
    X (false,l,a.2.2)

lemma ev_conjCoords (u x : MatGroup n K) (a : MatrixSlot n) :
    ev (conjCoords u a) x = entriesInv (x * u * x⁻¹) a := by
  rcases a with ⟨b,i,j⟩
  have he : (x*u*x⁻¹)⁻¹ = x*u⁻¹*x⁻¹ := by simp only [mul_inv_rev,inv_inv,mul_assoc]
  cases b <;> simp only [conjCoords,ev,entriesInv,map_sum,map_mul,eval_X,eval_C,
    Bool.false_eq_true,ite_false,ite_true,he,Units.val_mul,Matrix.mul_apply]

def byConj (u : MatGroup n K) (p : Reg n K) := bind₁ (conjCoords u) p

lemma ev_byConj (u x : MatGroup n K) (p : Reg n K) :
    ev (byConj u p) x = ev p (x * u * x⁻¹) := by
  unfold byConj ev
  rw [Orbit4.eval_bind]
  have h : (fun i => eval (entriesInv x) (conjCoords u i)) =
      entriesInv (x*u*x⁻¹) := funext (ev_conjCoords u x)
  rw [h]

def nilCoord (n : ℕ) (K : Type) [Field K] : Matrix (Fin n) (Fin n) (Reg n K) :=
  Matrix.of fun i j => X (true,i,j) - MvPolynomial.C ((1 : Sq K n) i j)

lemma ev_nil (x : MatGroup n K) (m : ℕ) (i j : Fin n) :
    ev ((nilCoord n K ^ m) i j) x = ((x.val - 1) ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    by_cases h : i = j <;> simp [ev,h]
  | succ m ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    unfold ev
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul]
    have hh := ih i l
    unfold ev at hh
    rw [hh]
    simp [nilCoord,entriesInv]

def Comms (G N : Subgroup (MatGroup n K)) : Set (MatGroup n K) :=
  {a | ∃ x ∈ G, ∃ y ∈ N, a = x*y*x⁻¹*y⁻¹}

lemma comms_subset (h : NormalIn N G) : Subgroup.closure (Comms G N) ≤ N := by
  apply (Subgroup.closure_le N).mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact N.mul_mem (h.2 x hx y hy) (N.inv_mem hy)

lemma comms_normal (h : NormalIn N G) (hc : ZClosed G) :
    NormalIn (hull (Subgroup.closure (Comms G N))) G := by
  let L := Subgroup.closure (Comms G N)
  refine ⟨hull_le ((comms_subset h).trans h.1) hc, ?_⟩
  intro g hg z hz p hp
  rw [← ev_right,← ev_left]
  apply hz
  intro y hy
  rw [ev_left,ev_right]
  apply hp
  refine Subgroup.closure_induction (k := Comms G N)
    (p := fun w _ => g*w*g⁻¹ ∈ L) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x,hx,t,ht,rfl⟩
    apply Subgroup.subset_closure
    exact ⟨_,G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg),_,h.2 g hg t ht,by group⟩
  · simp
  · intro x y _ _ hx hy
    convert L.mul_mem hx hy using 1
    group
  · intro x _ hx
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using L.inv_mem hx

lemma comms_uni (h : NormalIn N G) (hu : ∀ x ∈ N, (x.val - 1)^n = 0) :
    ∀ x ∈ hull (Subgroup.closure (Comms G N)), (x.val - 1)^n = 0 := by
  intro x hx
  ext i j
  rw [Matrix.zero_apply,← ev_nil]
  apply hx
  intro y hy
  rw [ev_nil,hu y (comms_subset h hy),Matrix.zero_apply]

set_option maxHeartbeats 1500000 in
lemma comms_irred (hi : ZIrreducible G) (hle : N ≤ G) :
    ZIrreducible (hull (Subgroup.closure (Comms G N))) := by
  apply hull_irred
  let L := Subgroup.closure (Comms G N)
  let good (y : MatGroup n K) := ∀ p q : Reg n K, ev p 1 ≠ 0 → ev q y ≠ 0 →
    ∃ u ∈ L, ev p u ≠ 0 ∧ ev q u ≠ 0
  have step (x a : MatGroup n K) (hx : good x) (ha : a ∈ Comms G N) : good (x*a) := by
    obtain ⟨g,hg,y,hy,rfl⟩ := ha
    intro p q hp hq
    obtain ⟨u,hu,hpu,hqu⟩ := hx p (right (g*y*g⁻¹*y⁻¹) q) hp (by rw [ev_right]; exact hq)
    have hp' : ev (byConj y (right y⁻¹ (left u p))) 1 ≠ 0 := by
      rw [ev_byConj,ev_right,ev_left,one_mul,inv_one,mul_one,mul_inv_cancel,mul_one]; exact hpu
    have hq' : ev (byConj y (right y⁻¹ (left u q))) g ≠ 0 := by
      rw [ev_byConj,ev_right,ev_left,← ev_right]; exact hqu
    obtain ⟨v,hv,h1,h2⟩ := hi _ _ ⟨1,G.one_mem,hp'⟩ ⟨g,hg,hq'⟩
    change ev _ _ ≠ 0 at h1 h2
    rw [ev_byConj,ev_right,ev_left] at h1 h2
    exact ⟨_,L.mul_mem hu (Subgroup.subset_closure (show v*y*v⁻¹*y⁻¹ ∈ Comms G N from
      ⟨v,hv,y,hy,rfl⟩)),h1,h2⟩
  have all (y : MatGroup n K) (hy : y ∈ L) : good y := by
    refine Subgroup.closure_induction_right (s := Comms G N) (p := fun z _ => good z)
      (fun _ _ hp hq => ⟨1,L.one_mem,hp,hq⟩) ?_ ?_ hy
    · exact fun _ _ _ ha hx => step _ _ hx ha
    · rintro x _ _ ⟨g,hg,y,hy,rfl⟩ hx
      apply step _ _ hx
      refine ⟨y*g,G.mul_mem (hle hy) hg,y⁻¹,N.inv_mem hy,?_⟩
      group
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  obtain ⟨u,hu,h1,h2⟩ := all (x⁻¹*y) (L.mul_mem (L.inv_mem hx) hy) (left x p) (left x q)
    (by rw [ev_left,mul_one]; exact hp) (by rw [ev_left,mul_inv_cancel_left]; exact hq)
  rw [ev_left] at h1 h2
  exact ⟨x*u,L.mul_mem hx hu,h1,h2⟩

end
end PinUnip



namespace PinUnip
noncomputable section
open ST FL PinDense ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a : Weight r}

open MvPolynomial in
lemma point_nil {R : Type} [CommRing R] [Algebra K R]
    (hu : ∀ x ∈ H, (x.val - 1)^n = 0) {g : GroupMatrices n R} (hg : Point H g) :
    (g.val - 1)^n = 0 := by
  have he (m : ℕ) (i j : Fin n) :
      aeval (vec g) ((nilCoord n K ^ m) i j) = ((g.val - 1)^m) i j := by
    induction m generalizing i j with
    | zero =>
      simp only [pow_zero,Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    | succ m ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul,ih]
      by_cases h : l = j <;> simp [nilCoord,vec,Matrix.one_apply,h]
  ext i j
  rw [Matrix.zero_apply,← he]
  apply hg
  intro y
  change PinDense.ev _ y.val = 0
  rw [ev_nil,hu _ y.property,Matrix.zero_apply]

open Polynomial hiding smul_pow
lemma powerNil {Y : Mat n K} {P : Mat n K[X]}
    (h0 : polyVal (0 : K) P = 1) (h1 : polyVal (tau K 2) P = 1 + dilation (tau K 2) Y)
    (hn : (polyVal (tau K (n+2)) P - 1)^n = 0) : Y^n = 0 := by
  have hzero : cmat (P-1) 0 = 0 := by rw [cmat_zero,map_sub,h0,map_one,sub_self]
  have dv (i j : Fin n) : ∃ q : K[X], (P-1) i j = X * q := by
    apply X_dvd_iff.mpr
    exact Matrix.ext_iff.mpr hzero i j
  choose f hf using dv
  let Q : Mat n K[X] := Matrix.of f
  have hQ : P - 1 = (X : K[X]) • Q := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul]
    exact hf i j
  have hy : cmat Q 0 = Y := by
    ext i j
    have he : polyVal (tau K 2) (P-1) = dilation (tau K 2) Y := by
      rw [map_sub,h1,map_one,add_sub_cancel_left]
    have hh := Matrix.ext_iff.mpr he i j
    rw [polyVal_apply,cut_aeval,hQ,Matrix.smul_apply,smul_eq_mul,map_mul,cut_X] at hh
    apply top_cancel (i := 0)
    change topCoeff K 0 * algebraMap K (Jet K 2) ((Q i j).coeff 0) = _
    rw [← top_eval,topCoeff,pow_one]
    exact hh
  have HN : polyVal (tau K (n+2)) ((P-1)^n) = 0 := by
    rw [map_pow,map_sub,map_one,hn]
  rw [hQ,smul_pow] at HN
  rw [← hy,cmat_zero,← map_pow,← cmat_zero]
  ext i j
  have hh := Matrix.ext_iff.mpr HN i j
  rw [polyVal_apply,cut_aeval,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh
  have he := X_pow_dvd_iff.mp (cut_zero.mp hh) n (by omega)
  rw [coeff_X_pow_mul'] at he
  simpa [cmat] using he

lemma tangent_nil [IsAlgClosed K] (hi : ZIrreducible H) (hc : ZClosed H)
    (hs : stable T H) (hu : ∀ x ∈ H, (x.val - 1)^n = 0)
    {Y : Mat n K} (hy : Y ∈ FL.tangent H) (hw : weight T a Y) :
    Y^n = 0 := by
  have ex (i : ℕ) : ∃ P Q, Seed T H a Y i P Q := by
    induction i with
    | zero => exact first_seed hy hw
    | succ i ih =>
      obtain ⟨p,q,h⟩ := ih
      obtain ⟨Z,W,_,_,hz⟩ := seed_step hi hc hs h
      exact ⟨_,_,hz⟩
  obtain ⟨P,Q,hseed⟩ := ex n
  obtain ⟨g,hg,he,_⟩ := hseed.atJet
  exact powerNil hseed.p0 hseed.p1 (he ▸ point_nil hu hg)

lemma diag_nil {Y : Mat n K} (hy : ∀ i j, i ≠ j → Y i j = 0) (hn : Y^n = 0) :
    Y = 0 := by
  have aux (m : ℕ) (i : Fin n) : (Y^m) i i = Y i i ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Matrix.mul_apply,Finset.sum_eq_single i,pow_succ,ih]
      · intro j _ hj
        rw [hy j i hj,mul_zero]
      · simp
  ext i j
  by_cases h : i = j
  · subst j
    have hv := aux n i
    rw [hn,Matrix.zero_apply] at hv
    exact eq_zero_of_pow_eq_zero hv.symm
  exact hy i j h

lemma diag_tangent (hd : ∀ x ∈ H, ∀ i j, i ≠ j → x.val i j = 0)
    {Y : Mat n K} (hy : Y ∈ FL.tangent H) : ∀ i j, i ≠ j → Y i j = 0 := by
  let S : Submodule K (Mat n K) :=
    ⟨⟨⟨{y | ∀ i j, i ≠ j → y i j = 0},by
      intro A B hA hB i j h
      rw [Matrix.add_apply,hA i j h,hB i j h,add_zero]⟩,fun _ _ _ => rfl⟩,by
      intro c A hA i j h
      rw [Matrix.smul_apply,hA i j h,smul_zero]⟩
  apply tangent_supported S _ hy
  intro x hx i j h
  rw [Matrix.sub_apply,hd x hx i j h,Matrix.one_apply_ne h,sub_zero]

end
end PinUnip

namespace PinUnip
noncomputable section
open ST FL PinDense ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G H : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a : Weight r}

lemma take_stream (hG : ZClosed G) (hiG : ZIrreducible G)
    (hc : ZClosed H) (hi : ZIrreducible H) (hs : stable T H) (hle : H ≤ G)
    (ha : a ≠ 0) (ho : occurs T H a)
    (hr : ∀ c ∈ posRay a, occurs T G c → c = a)
    (hl : ∀ Y Z : Mat n K, Y ≠ 0 → Y ∈ tangent G → weight T a Y →
      Z ∈ tangent G → weight T a Z → ∃ s : K, Z = s • Y) :
    posStream T G a ≤ H := by
  have ht : stable T G := stable_of_le T.inside
  have he : posStream T H a = posStream T G a := by
    apply equal_of_tangent (posStream_sub hle T a) (posStream_closed T hc a)
      (posStream_irred hs ha) (posStream_irred ht ha)
    intro Z hZ
    obtain ⟨D,f,hf,hd⟩ := decomp T _ (posStream_stable ht a) Z hZ
    rw [← hf]
    apply Submodule.sum_mem
    intro b hb
    by_cases hz : f b = 0
    · rw [hz]; exact Submodule.zero_mem _
    obtain ⟨hu,hw⟩ := hd b hb
    have hoc : occurs T (posStream T G a) b := ⟨_,hu,hz,hw⟩
    obtain ⟨hgo,hb'⟩ := (occurs_posStream_iff hiG hG ht ha).mp hoc
    have be := hr b hb' hgo
    subst b
    obtain ⟨Y,hy,hyn,hyw⟩ := ho
    have hg := tangent_mono (posStream_le T G a) hu
    obtain ⟨s,e⟩ := hl Y _ hyn (tangent_mono hle hy) hyw hg hw
    rw [e]
    exact Submodule.smul_mem _ s (tangent_posStream hi hc hs ha hy hyw)
  rw [← he]
  exact posStream_le T H a

lemma exists_weight (hd : ∀ x ∈ T.t.range, ∀ i j, i ≠ j → x.val i j = 0)
    (hcG : ZClosed G) (hiG : ZIrreducible G)
    (hc : ZClosed H) (hi : ZIrreducible H) (hs : stable T H) (hle : H ≤ G)
    (hu : ∀ x ∈ H, (x.val - 1)^n = 0) (hn : H ≠ ⊥) :
    ∃ a : Weight r, a ≠ 0 ∧ occurs T H a := by
  by_contra h
  have hbi : ZIrreducible (⊥ : Subgroup (MatGroup n K)) := by
    rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
    rw [Subgroup.mem_bot] at hx hy
    exact ⟨1,Subgroup.one_mem _,hx ▸ hp,hy ▸ hq⟩
  have hbc : ZClosed (⊥ : Subgroup (MatGroup n K)) := by
    intro g hg
    rw [Subgroup.mem_bot]
    apply Units.ext
    exact sub_eq_zero.mp (show g.val - 1 = 0 from
      (Submodule.mem_bot K).mp (obs_closed (H := ⊥) ⊥ true (by
        intro x hx
        rw [Subgroup.mem_bot] at hx
        subst x
        simp) _ hg))
  apply hn
  symm
  apply equal_of_tangent bot_le hbc hbi hi
  intro X hx
  obtain ⟨D,f,hf,hd'⟩ := decomp T _ hs X hx
  rw [← hf]
  apply Submodule.sum_mem
  intro a ha
  suffices f a = 0 by rw [this]; exact Submodule.zero_mem _
  obtain ⟨hy,hw⟩ := hd' a ha
  by_cases h0 : a = 0
  · subst a
    exact diag_nil (diag_tangent hd (zero_weight_le T hiG hcG _ (tangent_mono hle hy) hw))
      (tangent_nil hi hc hs hu hy hw)
  by_contra hn'
  exact h ⟨a,h0,_,hy,hn',hw⟩

theorem no_normal (T : TorusChart r G)
    (hd : ∀ x ∈ T.t.range, ∀ i j, i ≠ j → x.val i j = 0)
    (hc : ZClosed G) (hi : ZIrreducible G) (S : Set (Weight r))
    (move : ∀ a, a ≠ 0 → occurs T G a → ∃ b ∈ S, b ≠ 0 ∧
      ∃ g ∈ G, ∀ Y : Mat n K, weight T a Y → weight T b (g.val * Y * (g⁻¹).val))
    (rigid : ∀ b ∈ S, ∀ c ∈ posRay b, occurs T G c → c = b)
    (line : ∀ b ∈ S, ∀ Y Z : Mat n K, Y ≠ 0 → Y ∈ tangent G → weight T b Y →
      Z ∈ tangent G → weight T b Z → ∃ s : K, Z = s • Y)
    (exclude : ∀ U, NormalIn U G → (∀ x ∈ U, (x.val - 1)^n = 0) →
      ∀ b ∈ S, ¬ posStream T G b ≤ U) :
    ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥ := by
  intro N hN hu
  let L := N.map G.subtype
  have hn : NormalIn L G := by
    constructor
    · rintro _ ⟨y,_,rfl⟩
      exact y.property
    · rintro x hx _ ⟨y,hy,rfl⟩
      let g : G := ⟨x,hx⟩
      exact ⟨g*y*g⁻¹,hN.conj_mem y hy g,rfl⟩
  have hul : ∀ x ∈ L, (x.val - 1)^n = 0 := by
    rintro _ ⟨y,hy,rfl⟩
    exact hu y hy
  let U := hull (Subgroup.closure (Comms G L))
  have huc : ZClosed U := hull_closed _
  have hui : ZIrreducible U := comms_irred hi hn.1
  have hun : NormalIn U G := comms_normal hn hc
  have huu : ∀ x ∈ U, (x.val - 1)^n = 0 := comms_uni hn hul
  have hus : stable T U := fun t => hun.2 _ (T.inside ⟨t,rfl⟩)
  have hub : U = ⊥ := by
    by_contra hne
    obtain ⟨a,ha,hoa⟩ := exists_weight hd hc hi huc hui hus hun.1 huu hne
    obtain ⟨b,hb,hbn,g,hg,hmove⟩ := move a ha (occurs_mono hun.1 hoa)
    obtain ⟨Y,hy,hyn,hw⟩ := hoa
    have hnz : g.val * Y * (g⁻¹).val ≠ 0 := by
      intro h
      have e := congrArg (fun Z : Mat n K => (g⁻¹).val * Z * g.val) h
      apply hyn
      have eg : (g⁻¹).val * g.val = 1 := g.inv_val
      simpa only [← mul_assoc,eg,one_mul,mul_zero,zero_mul,
        show Y * (g⁻¹).val * g.val = Y by rw [mul_assoc,eg,mul_one]] using e
    have hob : occurs T U b :=
      ⟨_,tangent_conj g (hun.2 g hg) hy,hnz,hmove Y hw⟩
    exact exclude U hun huu b hb (take_stream hc hi huc hui hus hun.1 hbn hob
      (rigid b hb) (line b hb))
  apply le_bot_iff.mp
  intro y hy
  have ht : y.val ∈ T.t.range := by
    apply T.maximal _ y.property
    intro t
    have he : T.t t * y.val * (T.t t)⁻¹ * y.val⁻¹ ∈ U :=
      le_hull _ (Subgroup.subset_closure (show _ ∈ Comms G L from
        ⟨_,T.inside (show T.t t ∈ T.t.range from ⟨t,rfl⟩),
          _,show y.val ∈ L from ⟨y,hy,rfl⟩,rfl⟩))
    rw [hub,Subgroup.mem_bot] at he
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)).symm
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Units.ext
  apply sub_eq_zero.mp
  apply diag_nil _ (hu y hy)
  intro i j h
  rw [Matrix.sub_apply,hd _ ht i j h,Matrix.one_apply_ne h,sub_zero]

end
end PinUnip

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))

variable [IsAlgClosed K] {T : TorusChart r (group K p)}
variable (ht : T.t = tau K p.w) (hn : ∀ i, seen p i)

include ht hn in
theorem rooted (s : B.support) :
    RootMap T (group K p) (xp B s) (U K p s) := by
  refine ⟨basic_ne s,cu_zero K _,cu_add K _,pos_in p s,?_,?_,?_⟩
  · intro i j
    obtain ⟨f,hf⟩ := ev_curve (K:=K) (p.rank s).pos (MvPolynomial.X (true,i,j))
    refine ⟨f,fun x => ?_⟩
    rw [← hf,PinDense.ev,MvPolynomial.eval_X]
    rfl
  · have hne : divTerm K (p.up s) 1 ≠ 0 := by rw [first];exact (hn s K).1
    obtain ⟨u,v,hu⟩ : ∃ u v, divTerm K (p.up s) 1 u v ≠ 0 := by
      by_contra! h;exact hne (Matrix.ext h)
    have he : p.w u - p.w v = xp B s := by simpa using support_term K (p.rank s).plus 1 u v hu
    refine ⟨MvPolynomial.X (u,v) * MvPolynomial.C ((divTerm K (p.up s) 1 u v)⁻¹),fun x => ?_⟩
    rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    change curve K (p.up s) x u v * _ = _
    rw [entry_one p s u v he x,mul_inv_cancel_right₀ hu]
  · intro t x
    rw [ht]
    exact normalizeCurve _ (p.rank s).plus t x

theorem diag_trivial (f : Fin n → K) (h : (Matrix.diagonal f - 1)^n = 0) :
    Matrix.diagonal f = 1 := by
  rw [← Matrix.diagonal_one,Matrix.diagonal_sub, Matrix.diagonal_pow] at h
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  have hi := congrArg (fun A : Sq K n => A i i) h
  simp only [Matrix.diagonal_apply_eq,Pi.pow_apply,Matrix.zero_apply] at hi
  exact sub_eq_zero.mp (Classical.byContradiction (fun he => pow_ne_zero n he hi))

include ht hn in
theorem exclude (L : Subgroup (MatGroup n K)) (hL : NormalIn L (group K p))
    (hu : ∀ x ∈ L, (x.val - 1)^n = 0) (s : B.support) :
    ¬ posStream T (group K p) (xp B s) ≤ L := by
  intro h
  have hp (x : K) : U K p s x ∈ L := h (stream_le_posStream T (group K p) _
    (root_in_stream (PinDense.hull_closed _) (rooted p ht hn s) x))
  let g := U K p s 1 * Vn K p s (-1) * U K p s 1
  have hg : g ∈ group K p := (group K p).mul_mem ((group K p).mul_mem
    (pos_in p s 1) (neg_in p s (-1))) (pos_in p s 1)
  have hm (x : K) : Vn K p s x ∈ L := by
    have he : g * U K p s (-x) * g⁻¹ = Vn K p s x := by
      apply (mul_inv_eq_iff_eq_mul).mpr
      apply Units.ext
      have eq := (p.rank s).weyl_curve K (-x)
      rw [neg_neg] at eq
      exact eq
    rw [← he]
    exact hL.2 _ hg _ (hp _)
  let W := fun x : K => U K p s x * Vn K p s (-x⁻¹) * U K p s x
  have hw (x : K) : W x ∈ L := L.mul_mem (L.mul_mem (hp x) (hm _)) (hp x)
  have he (z : Kˣ) : (fun j => z ^ yp B s j) = (1 : SplitPoints r K) := by
    apply T.injective
    rw [ht,map_one]
    apply Units.ext
    have ez : Units.mk0 z.val z.ne_zero = z := Units.ext rfl
    have hv := cochar_in (w:=p.w) (yp B s) z.val z.ne_zero
    rw [ez] at hv
    rw [hv,Units.val_one]
    have eq := hu _ (L.mul_mem (hw 1) (hw (-(1/z.val))))
    change (move (p.up s) (p.dn s) (1:K) * move (p.up s) (p.dn s) (-(1/z.val)) - 1)^n = 0 at eq
    rw [(p.rank s).move_pair one_ne_zero z.ne_zero] at eq
    exact diag_trivial _ eq
  have hy : yp B s = 0 := by
    funext j
    exact PinMatrix.all_zpow_one (k:=K) (fun z => congrFun (he z) j)
  have hpair := (p.rank s).pair
  simp [hy,pairing] at hpair

include hn in
theorem realization (hs : Submodule.span ℤ (Set.range p.w) = ⊤) :
    Model (group K p) p.w D := by
  obtain ⟨T,hT⟩ := chart (K:=K) p hs
  have hc : ZClosed (group K p) := PinDense.hull_closed _
  have hi := irred (K:=K) p hs
  have hd : ∀ x ∈ T.t.range, ∀ i j, i ≠ j → x.val i j = 0 := by
    rintro _ ⟨t,rfl⟩ i j ne
    rw [hT,tau_val,PinMatrix.T]
    exact Matrix.diagonal_apply_ne _ ne
  refine ⟨?_,hc,?_,span_formula hs,fun t => ⟨_,tin p ⟨t,rfl⟩,rfl⟩,center p hs,?_⟩
  · intro f g h
    by_contra! hu
    obtain ⟨x,hx,hf,hg⟩ := hi f g (by simpa using! hu.1) (by simpa using! hu.2)
    have e := h x hx
    rw [map_mul] at e
    exact mul_ne_zero hf hg e
  · apply PinUnip.no_normal T hd hc hi (Set.range (xp B))
    · intro a ha ho
      obtain ⟨b,hb⟩ := any_root p hT hn a ha ho
      obtain ⟨i,he⟩ := transport p hT ⟨(a,b),hb⟩
      exact ⟨_,⟨i,rfl⟩,basic_ne i,he⟩
    · rintro _ ⟨i,rfl⟩ _ h ho
      exact rigid p hT hn i h ho
    · rintro _ ⟨i,rfl⟩
      exact line p hT hn i
    · rintro L hL hu _ ⟨i,rfl⟩
      exact exclude p hT hn L hL hu i
  · intro a b
    have ht' : ∀ t, (T.t t).val = tor p.w t := by intro t;rw [hT];rfl
    rw [actual p hT hn hs a b]
    refine and_congr (and_congr_right fun _ => ?_) (coroot_bridge ht')
    constructor
    · rintro ⟨Y,hY,hy,hw⟩
      exact ⟨Y,(PinLines.pin_iff ht').mpr ⟨hy,hY,hw⟩⟩
    · rintro ⟨Y,h⟩
      obtain ⟨hy,hY,hw⟩ := (PinLines.pin_iff ht').mp h
      exact ⟨Y,hY,hy,hw⟩

end
end MinWeights.Data

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))


def IntegralLine (a : Kˣ → MatGroup n K) : Prop :=
  a 1 = 1 ∧ ∀ i : MatrixSlot n, ∃ (d : ℕ) (f : Polynomial ℤ), ∀ t : Kˣ,
    t.val^d * entriesInv (a t) i = f.eval₂ (Int.castRingHom K) t.val

theorem eval_int_curve (A : Matrix (Fin n) (Fin n) ℤ) (f : Polynomial ℤ) (t : K)
    (i j : Fin n) :
    (curve (Polynomial ℤ) A f i j).eval₂ (Int.castRingHom K) t =
      curve K A (f.eval₂ (Int.castRingHom K) t) i j := by
  have hc (a : ℤ) : Polynomial.eval₂ (Int.castRingHom K) t (a : Polynomial ℤ) = (a:K) :=
    map_intCast (Polynomial.eval₂RingHom (Int.castRingHom K) t) a
  simp [hc,curve,divTerm,Matrix.one_apply,apply_ite,Polynomial.eval₂_add,
    Polynomial.eval₂_mul,Polynomial.eval₂_pow]

theorem rootLine {A : Matrix (Fin n) (Fin n) ℤ} (h : Divided A) :
    IntegralLine (fun z : Kˣ => curveUnit K A h (z.val - 1)) := by
  refine ⟨by simpa using cu_zero K h,?_⟩
  rintro ⟨b,i,j⟩
  let f : Polynomial ℤ := Polynomial.X - 1
  refine ⟨0,curve (Polynomial ℤ) A (if b then f else -f) i j,fun t => ?_⟩
  rw [eval_int_curve]
  cases b <;> simp [entriesInv,curveUnit,f]

theorem unitLaurent (m : ℤ) :
    ∃ (d : ℕ) (f : Polynomial ℤ), ∀ z : Kˣ,
      z.val^d * (z ^ m).val = f.eval₂ (Int.castRingHom K) z.val := by
  refine ⟨(-m).toNat,Polynomial.X ^ m.toNat,fun z => ?_⟩
  have he : z ^ (-m).toNat * z ^ m = z ^ m.toNat := by
    rw [← zpow_natCast,← zpow_add,← zpow_natCast,show ((-m).toNat:ℤ) + m = m.toNat by omega]
  simpa [Polynomial.eval₂_pow] using congrArg Units.val he

def singleT (l : Fin r) (z : Kˣ) : SplitPoints r K := fun i => if i = l then z else 1

theorem torLine (l : Fin r) :
    IntegralLine (fun z : Kˣ => tau K w (singleT l z)) := by
  refine ⟨?_,?_⟩
  · have e : singleT l (1:Kˣ) = 1 := by ext i;simp [singleT]
    exact (congrArg (tau K w) e).trans (map_one _)
  rintro ⟨b,i,j⟩
  have hv (z : Kˣ) :
      entriesInv (tau K w (singleT l z)) (b,i,j) =
        if i = j then (z ^ (if b then w i l else -(w i l))).val else 0 := by
    have eq : PinMatrix.ev (singleT l z) (w i) = z ^ w i l := PinMatrix.ev_single l z (w i)
    cases b <;> simp [entriesInv,tau,PinMatrix.T,Matrix.diagonal_apply,eq,zpow_neg]
  by_cases e : i = j
  · obtain ⟨d,f,h⟩ := unitLaurent (K:=K) (if b then w i l else -(w i l))
    exact ⟨d,f,fun z => by rw [hv,ite_eq_left e,h]⟩
  exact ⟨0,0,fun z => by simp [hv,e]⟩

end
end MinWeights.Data
