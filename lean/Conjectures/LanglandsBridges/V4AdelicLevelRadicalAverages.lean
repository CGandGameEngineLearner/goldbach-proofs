import Mathlib
import Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
import Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice.Bounds
open ResearchSupport.Defs.Ramanujan Filter Topology
namespace RadA
noncomputable section
variable {F I k : Type} [Field F] [Field k] [Fintype I] [DecidableEq I]
open TMA
section
open Polynomial
variable [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
def cmpPow (k : Type) [Field k] (d m : ℕ) :=
  ∀ x : k, (1+x^d)^m = (1+x^m)^d

include p in
theorem cdvd {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (h : cmpPow k d m) (hn : ¬ m ∣ d) : p ∣ m := by
  have t : expand k d ((1+X)^m) = expand k m ((1+X)^d) := by
    apply Polynomial.funext
    intro x
    simp only [map_pow, map_add, map_one, expand_X, eval_pow, eval_one, eval_add, eval_X]
    exact h x
  have b := congrArg (fun f : k[X] => f.coeff d) t
  simp only [coeff_expand hd,coeff_expand hm, if_neg hn, if_pos (dvd_refl d),
    Nat.div_self hd,coeff_one_add_X_pow,Nat.choose_one_right] at b
  exact (CharP.cast_eq_zero_iff k p _).mp b

include p in
theorem cdivp {d m : ℕ} (h : cmpPow k d (p*m)) : cmpPow k d m := by
  intro x
  apply frobenius_inj k p
  change ((1+x^d)^m)^p = ((1+x^m)^d)^p
  rw [←pow_mul, mul_comm m, h x, ← pow_mul _ d p, mul_comm d,
    pow_mul _ p d, add_pow_char _ _ p, one_pow, ← pow_mul x m, mul_comm m]

include p in
theorem dc {d m : ℕ} (hd : 0 < d) (hm : d < m) (h : cmpPow k d m) : d ∣ m := by
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    by_contra hn
    have a := cdvd p hd (hd.trans hm) h (Nat.not_dvd_of_pos_of_lt hd hm)
    have b := cdvd p (hd.trans hm) hd (k:=k) (fun x => (h x).symm) hn
    obtain ⟨u,rfl⟩ := a
    obtain ⟨v,rfl⟩ := b
    have hu : 0 < u := Nat.pos_of_mul_pos_left (hd.trans hm)
    have hv : 0 < v := Nat.pos_of_mul_pos_left hd
    have hh : cmpPow k u (p*v) := fun x => (cdivp p h x).symm
    exact hn (Nat.mul_dvd_mul_left p (ih u (lt_mul_of_one_lt_left hu (Fact.out : p.Prime).one_lt)
      hv (Nat.lt_of_mul_lt_mul_left hm) (fun x => (cdivp p hh x).symm)))

include p in
theorem addAux [IsAlgClosed k] {d m : ℕ} (hd : 0 < d) (hm : d < m) (hn : ¬ d ∣ m) :
    ∃ s t u : k, s^d+t^d=u^d ∧ s^m+t^m≠u^m := by
  by_contra! h
  apply hn
  apply dc p hd hm (k:=k)
  intro x
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (1+x^d) hd
  have e := h 1 x s (by simpa using hs.symm)
  rw [one_pow] at e
  rw [e,←hs, ←pow_mul,←pow_mul,mul_comm]
end
def bound (w : I → ℤ) := Finset.univ.sup (fun t : I × I => (w t.1 - w t.2).toNat)

def up (w : I → ℤ) (d : ℕ) (x : M I k) :=
  ∀ i j, w i - w j < (d : ℤ) → x i j = 0

def part (w : I → ℤ) (d : ℕ) (x : M I k) : M I k :=
  Matrix.of fun i j => if w i - w j = (d : ℤ) then x i j else 0

def dif (x : U I k) := x.val - 1
def lead (w : I → ℤ) (d : ℕ) (x : U I k) := part w d (dif x)
def depth (w : I → ℤ) (d : ℕ) (x : U I k) := up w d (dif x)

variable {w : I → ℤ} {d m a : ℕ} {x y : U I k} {X Y : M I k}

theorem upper (w : I → ℤ) (i j : I) : w i - w j ≤ (bound w : ℤ) := by
  have a : (w i - w j).toNat ≤ bound w :=
    Finset.le_sup (f:=fun t : I × I => (w t.1 - w t.2).toNat) (Finset.mem_univ (i,j))
  omega

theorem up.zero (w : I → ℤ) (d : ℕ) : up w d (0 : M I k) := fun i j _ => rfl

theorem up.mono (hx : up w m X) (h : d ≤ m) : up w d X :=
  fun i j h' => hx i j (by omega)

theorem up.add (hx : up w d X) (hy : up w d Y) : up w d (X+Y) := by
  intro i j h
  rw [Matrix.add_apply,hx i j h,hy i j h,add_zero]

theorem up.sub (hx : up w d X) (hy : up w d Y) : up w d (X-Y) := by
  intro i j h
  rw [Matrix.sub_apply,hx i j h,hy i j h,sub_zero]

theorem up.mul (hx : up w d X) (hy : up w m Y) : up w (d+m) (X*Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : w i - w l < (d : ℤ)
  · rw [hx i l hl,zero_mul]
  · rw [hy l j (by omega),mul_zero]

theorem up.pow (hx : up w 1 X) (n : ℕ) : up w n (X^n) := by
  induction n with
  | zero =>
    intro i j h
    simp [Matrix.one_apply, show i ≠ j by intro hi; subst j; omega]
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem up.finish (hx : up w d X) (h : bound w < d) : X = 0 := by
  ext i j
  exact hx i j (by have := upper w i j; omega)

theorem up.part (hx : up w m X) (h : d < m) : RadA.part w d X = 0 := by
  ext i j
  by_cases e : w i - w j = (d:ℤ)
  · simp [RadA.part,e,hx i j (by omega)]
  · simp [RadA.part,e]

theorem up.next (hx : up w d X) (h : RadA.part w d X = 0) : up w (d+1) X := by
  intro i j hij
  by_cases he : w i - w j = (d:ℤ)
  · simpa [RadA.part,he] using congrArg (fun z : M I k => z i j) h
  · exact hx i j (by omega)

theorem dif_mul (x y : U I k) : dif (x*y) = dif x + dif y + dif x*dif y := by
  simp only [dif,Units.val_mul]
  noncomm_ring

theorem depth.one (w : I → ℤ) (d : ℕ) : depth w d (1 : U I k) := by
  simp only [depth,dif,Units.val_one,sub_self]; exact up.zero w d

theorem depth.mono (hx : depth w m x) (h : d ≤ m) : depth w d x := up.mono hx h

theorem depth.mul (hx : depth w d x) (hy : depth w d y) : depth w d (x*y) := by
  unfold depth
  rw [dif_mul]
  exact ((up.add hx hy).add ((up.mul hx hy).mono (by omega)))

theorem depth.pow (hx : depth w d x) (n : ℕ) : depth w d (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact depth.one w d
  | succ n ih => rw [pow_succ];exact ih.mul hx

theorem depth.finish (hx : depth w d x) (h : bound w < d) : x = 1 :=
  Units.ext (sub_eq_zero.mp (up.finish hx h))

theorem depth.next (hx : depth w d x) (h : lead w d x = 0) : depth w (d+1) x :=
  up.next hx h

theorem depth.part (hx : depth w d x) (h : m < d) : lead w m x = 0 := up.part hx h
theorem depth.inv (hx : depth w d x) (hd : 0 < d) : depth w d x⁻¹ := by
  have hh : up w d (dif x ^ 0 * dif x⁻¹) := by
    refine Nat.decreasingInduction' (motive := fun n => up w d (dif x ^ n * dif x⁻¹))
      ?_ (show 0 ≤ bound w + 1 by omega) ?_
    · intro n _ _ ih
      have he : dif x * dif x⁻¹ = 0 - dif x - dif x⁻¹ := by
        have ht := dif_mul x x⁻¹
        rw [mul_inv_cancel, dif, Units.val_one,sub_self] at ht
        conv_rhs => rw [ht]
        abel
      rw [pow_succ, mul_assoc, he, mul_sub, mul_sub, mul_zero] at ih
      have hf : up w d (dif x ^ n * dif x) :=
        ((up.pow (hx.mono (show 1 ≤ d by omega)) n).mul hx).mono (by omega)
      simpa using ((up.zero w d).sub hf).sub ih
    · rw [(up.pow (hx.mono (show 1 ≤ d by omega)) _).finish (Nat.lt_succ_self _),zero_mul]
      exact up.zero w d
  simpa [depth] using hh

theorem part_add (w : I → ℤ) (d : ℕ) (X Y : M I k) :
    part w d (X+Y) = part w d X + part w d Y := by
  ext i j
  simp [part];split <;> simp

theorem part_sub (w : I → ℤ) (d : ℕ) (X Y : M I k) :
    part w d (X-Y) = part w d X - part w d Y := by
  ext i j
  simp [part];split <;> simp

theorem lead_mul (hx : depth w d x) (hy : depth w m y) (h : a < d+m) :
    lead w a (x*y) = lead w a x + lead w a y := by
  rw [lead, dif_mul,part_add,part_add,(up.mul hx hy).part h,add_zero];rfl

theorem lead_one (w : I → ℤ) (d : ℕ) : lead w d (1 : U I k) = 0 :=
  (depth.one w (d+1)).part (Nat.lt_succ_self d)

theorem lead_inv (hx : depth w d x) (hd : 0 < d) : lead w d x⁻¹ = -lead w d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←lead_mul (hx.inv hd) hx (by omega),inv_mul_cancel,lead_one]

theorem depth.adjust (hx : depth w 1 x) (hy : depth w 1 y)
    (h : ∀ a, 0 < a → a < d → lead w a x = lead w a y) (hd : 0 < d) :
    depth w d (x*y⁻¹) ∧ lead w d (x*y⁻¹) = lead w d x - lead w d y := by
  have hh {m} (hm : depth w m (x*y⁻¹)) (hp : 0 < m) :
      lead w m (x*y⁻¹) = lead w m x - lead w m y := by
    apply eq_sub_of_add_eq
    rw [←lead_mul hm hy (by omega), inv_mul_cancel_right]
  suffices hn : depth w d (x*y⁻¹) from ⟨hn,hh hn hd⟩
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d; exact hx.mul (hy.inv (by decide))
    have hm := ih (fun a ha h' => h a ha (by omega)) (by omega)
    exact hm.next (by rw [hh hm (by omega),h d (by omega) (by omega),sub_self])
def clean (w : I → ℤ) (d m : ℕ) (x : U I k) :=
  ∀ a, a < m → ¬ d ∣ a → lead w a x = 0

theorem clean.less (h : clean w d m x) (ha : a ≤ m) : clean w d a x :=
  fun b hb => h b (by omega)

theorem clean.ent (h : clean w d m x) (hx : depth w 1 x) {i j : I}
    (hn : dif x i j ≠ 0) (hlt : w i - w j < (m:ℤ)) :
    d ∣ (w i - w j).toNat := by
  have hp : 1 ≤ w i - w j := by
    by_contra! hn'
    exact hn (hx i j (by omega))
  by_contra hd
  have q := h _ (by omega) hd
  apply hn
  simpa [lead,part,Int.toNat_of_nonneg (show 0 ≤ w i - w j by omega)] using
    congrArg (fun z : M I k => z i j) q

theorem clean.mulLead (hx : depth w 1 x) (hy : depth w 1 y)
    (cx : clean w d a x) (cy : clean w d a y) (ha : ¬ d ∣ a) :
    lead w a (x*y) = lead w a x + lead w a y := by
  have hz : part w a (dif x * dif y) = 0 := by
    ext i j
    simp only [part, Matrix.of_apply, Matrix.zero_apply]
    split
    next he =>
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases l : dif x i t = 0
      · rw [l,zero_mul]
      by_cases r : dif y t j = 0
      · rw [r,mul_zero]
      have lp : 1 ≤ w i - w t := by_contra fun h => l (hx i t (by omega))
      have rp : 1 ≤ w t - w j := by_contra fun h => r (hy t j (by omega))
      exfalso
      apply ha
      rw [show a=(w i-w t).toNat + (w t-w j).toNat by omega]
      exact dvd_add (cx.ent hx l (by omega)) (cy.ent hy r (by omega))
    next => rfl
  rw [lead,dif_mul,part_add,hz,add_zero,part_add];rfl

theorem clean.mul (hx : depth w 1 x) (hy : depth w 1 y)
    (cx : clean w d m x) (cy : clean w d m y) : clean w d m (x*y) := by
  intro a ha hn
  rw [mulLead hx hy (cx.less ha.le) (cy.less ha.le) hn,cx _ ha hn,cy _ ha hn,add_zero]

structure Graded (w : I → ℤ) (H : Subgroup (U I k)) : Prop where
  scale : ∀ {x}, x ∈ H → depth w 1 x → ∀ t : k, ∃ y ∈ H, depth w 1 y ∧
    ∀ a, lead w a y = t^a • lead w a x

variable {H : Subgroup (U I k)}

theorem Graded.dilate (hg : Graded w H) (hx : x ∈ H) (h : depth w d x) (hd : 0 < d) (t : k) :
    ∃ y ∈ H, depth w d y ∧ ∀ a, lead w a y = t^a • lead w a x := by
  obtain ⟨y,hy,hy1,e⟩ := hg.scale hx (h.mono hd) t
  refine ⟨y,hy,?_,e⟩
  have eq := (depth.adjust hy1 (depth.one w 1 (k:=k))
    (d:=d) (fun a _ ha => by rw [e,h.part ha,smul_zero,lead_one]) hd).1
  simpa using eq

section
variable [IsAlgClosed k]
def Graded.layer (hg : Graded w H) (d : ℕ) (hd : 0 < d) : Submodule k (M I k) :=
  Submodule.ofLinearComb {z | ∃ x ∈ H, depth w d x ∧ lead w d x = z}
    ⟨0,1,H.one_mem,depth.one w d,lead_one w d⟩ (by
    rintro _ ⟨x,hx,h,rfl⟩ _ ⟨y,hy,i,rfl⟩ z t
    obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hd
    obtain ⟨v,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hd
    obtain ⟨a,ha,da,ea⟩ := hg.dilate hx h hd u
    obtain ⟨b,hb,db,eb⟩ := hg.dilate hy i hd v
    exact ⟨a*b,H.mul_mem ha hb,da.mul db,by rw [lead_mul da db (by omega),ea,eb]⟩)
variable (hg : Graded w H)
def tidy (w : I → ℤ) (H : Subgroup (U I k)) (d : ℕ) (x : U I k) :=
  ∀ m, d < m → ∀ y ∈ H, depth w m y → lead w m y = lead w m x → lead w m x = 0

theorem liftTidy (hx : x ∈ H) (dx : depth w d x) (hd : 0 < d) :
    ∃ y ∈ H, depth w d y ∧ lead w d y = lead w d x ∧ tidy w H d y := by
  suffices st : ∀ n, ∃ y ∈ H, depth w d y ∧ lead w d y = lead w d x ∧
      ∀ m, d < m → m < n → ∀ z ∈ H, depth w m z → lead w m z = lead w m y → lead w m y = 0 by
    obtain ⟨y,hy,dy,e,u⟩ := st (bound w+1)
    refine ⟨y,hy,dy,e,?_⟩
    intro m hm z hz dz he
    by_cases hb : bound w < m
    · rw [←he,dz.finish hb,lead_one]
    · exact u m hm (by omega) z hz dz he
  intro n
  induction n with
  | zero => exact ⟨x,hx,dx,rfl,fun m _ h => by omega⟩
  | succ n ih =>
    obtain ⟨y,hy,dy,e,u⟩ := ih
    by_cases c : d < n ∧ ∃ z ∈ H, depth w n z ∧ lead w n z = lead w n y
    · obtain ⟨ht,z,hz,dz,ez⟩ := c
      have dp := dz.inv (by omega)
      have low (i) (hi : i < n) : lead w i (y*z⁻¹) = lead w i y := by
        rw [lead_mul dy dp (by omega),dp.part hi,add_zero]
      refine ⟨y*z⁻¹,H.mul_mem hy (H.inv_mem hz),dy.mul (dp.mono ht.le),(low d ht).trans e,?_⟩
      intro m hm hn a ha da ea
      by_cases en : m = n
      · subst m
        rw [lead_mul dy dp (by omega),lead_inv dz (by omega),ez,add_neg_cancel]
      · rw [low m (by omega)] at ea ⊢
        exact u m hm (by omega) a ha da ea
    · refine ⟨y,hy,dy,e,?_⟩
      intro m hm hn z hz dz he
      rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl|hl
      · exact (c ⟨hm,z,hz,dz,he⟩).elim
      · exact u m hm hl z hz dz he

def Pure (w : I → ℤ) (H : Subgroup (U I k)) (d : ℕ) :=
  ∀ x ∈ H, depth w d x → ∃ y ∈ H, depth w d y ∧ lead w d y = lead w d x ∧
    ∀ m, ¬ d ∣ m → lead w m y = 0

theorem isolate (hm : d < m) (hn : ¬d ∣ m) (hd : 0 < d)
    (ih : ∀ e, d < e → e < m → Pure w H e)
    (hx : x ∈ H) (hy : y ∈ H) (dx : depth w d x) (dy : depth w d y)
    (cx : clean w d m x) (cy : clean w d m y) (he : lead w d x = lead w d y) :
    ∃ z ∈ H, depth w m z ∧ lead w m z = lead w m x - lead w m y := by
  have st (n : ℕ) (nle : n ≤ m) : ∃ t ∈ H, depth w d t ∧ clean w d m t ∧
      lead w m t = lead w m x ∧ ∀ a, a < n ∨ a ≤ d → lead w a t = lead w a y := by
    induction n with
    | zero =>
      refine ⟨x,hx,dx,cx,rfl,?_⟩
      intro a ha
      rcases (show a ≤ d by omega).eq_or_lt with rfl | lt
      · exact he
      · rw [dx.part lt,dy.part lt]
    | succ n hi =>
      obtain ⟨t,ht,dt,ct,em,est⟩ := hi (by omega)
      by_cases he' : lead w n t = lead w n y
      · refine ⟨t,ht,dt,ct,em,?_⟩
        intro a ha
        by_cases e : a=n
        · subst a; exact he'
        · exact est a (by omega)
      have hnd : d < n := lt_of_not_ge fun h => he' (est n (.inr h))
      have hnm : n < m := by omega
      have dv : d ∣ n := by
        by_contra h
        exact he' (by rw [ct _ hnm h,cy _ hnm h])
      obtain ⟨da,ea⟩ := depth.adjust (dy.mono hd) (dt.mono hd)
        (d:=n) (fun a _ ha => (est a (.inl ha)).symm) (by omega)
      obtain ⟨v,hv,dv',ev,pv⟩ := ih n hnd hnm _ (H.mul_mem hy (H.inv_mem ht)) da
      have cv : clean w d m v := fun a _ h => pv _ (fun e => h (dv.trans e))
      have vt := dv'.mono (show 1 ≤ n by omega)
      refine ⟨v*t,H.mul_mem hv ht,(dv'.mono hnd.le).mul dt,clean.mul vt (dt.mono hd) cv ct,?_,?_⟩
      · rw [clean.mulLead vt (dt.mono hd) cv ct hn, pv _ (fun e => hn (dv.trans e)),zero_add,em]
      · intro a ha
        rw [lead_mul dv' dt (by omega)]
        by_cases e : a=n
        · subst a;rw [ev,ea,sub_add_cancel]
        · rw [dv'.part (show a<n by omega),zero_add,est a (by omega)]
  obtain ⟨t,ht,dt,_,em,est⟩ := st m le_rfl
  obtain ⟨dz,ez⟩ := depth.adjust (dt.mono hd) (dy.mono hd)
    (d:=m) (fun a _ ha => est a (.inl ha)) (by omega)
  exact ⟨_,H.mul_mem ht (H.inv_mem hy),dz,by rw [ez,em]⟩
section
variable (p : ℕ) [Fact p.Prime] [CharP k p]
include hg p

theorem tidySupp (hx : x ∈ H) (dx : depth w d x) (hd : 0 < d)
    (ih : ∀ e, d < e → Pure w H e) (ht : tidy w H d x) :
    ∀ m, ¬d ∣ m → lead w m x = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m lower =>
    intro hn
    rcases lt_trichotomy m d with l|rfl|g
    · exact dx.part l
    · exact (hn (dvd_refl _)).elim
    obtain ⟨s,t,u,ad,ne⟩ := addAux (k:=k) p hd g hn
    have dil (a : k) : ∃ y ∈ H, depth w d y ∧ clean w d m y ∧
        ∀ b, lead w b y = a^b • lead w b x := by
      obtain ⟨y,hy,dy,e⟩ := hg.dilate hx dx hd a
      exact ⟨y,hy,dy,fun b hb h => by rw [e,lower b hb h,smul_zero],e⟩
    obtain ⟨y,hy,dy,cy,ey⟩ := dil s
    obtain ⟨z,hz,dz,cz,ez⟩ := dil t
    obtain ⟨v,hv,dv,cv,ev⟩ := dil u
    have ep : lead w d (y*z) = lead w d v := by
      rw [lead_mul dy dz (by omega),ey,ez,ev,←add_smul,ad]
    obtain ⟨r,hr,dr,er⟩ := isolate g hn hd (fun a ha _ => ih a ha)
      (H.mul_mem hy hz) hv (dy.mul dz) dv (clean.mul (dy.mono hd) (dz.mono hd) cy cz) cv ep
    rw [clean.mulLead (dy.mono hd) (dz.mono hd) cy cz hn,ey,ez,ev,←add_smul,←sub_smul] at er
    let l := hg.layer m (hd.trans g)
    have hr' : (s^m+t^m-u^m) • lead w m x ∈ l := ⟨r,hr,dr,er⟩
    have hx' := l.smul_mem (s^m+t^m-u^m)⁻¹ hr'
    rw [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at hx'
    obtain ⟨r',hr',dr',er'⟩ := hx'
    exact ht m g _ hr' dr' er'

theorem allPure (d : ℕ) (hd : 0 < d) : Pure w H d := by
  have out (m) (hm : bound w < m) : Pure w H m := by
    intro x hx dx
    rw [dx.finish hm]
    exact ⟨_,H.one_mem,depth.one _ _,rfl,fun a _ => lead_one _ _⟩
  by_cases gt : bound w < d
  · exact out d gt
  suffices s : ∀ e, d ≤ e → Pure w H e from s d le_rfl
  refine Nat.decreasingInduction' (motive := fun i => ∀ e, i ≤ e → Pure w H e)
    ?_ (show d ≤ bound w + 1 by omega) (fun e he => out e (by omega))
  intro m _ hm ih e he
  rcases he.eq_or_lt with rfl|lt
  · intro x hx dx
    obtain ⟨y,hy,dy,h,t⟩ := liftTidy hx dx (hd.trans_le hm)
    exact ⟨y,hy,dy,h,tidySupp hg p hy dy (hd.trans_le hm) ih t⟩
  · exact ih e lt
end
def sep (F : Type) [Field F] (z : M I (B F)) := ∀ i j, IsSeparable F (z i j)
def desc (σ : G F →* Equiv.Perm I) (z : M I (B F)) :=
  sep F z ∧ ∀ g : G F, ∀ i j, z (σ g i) (σ g j) = g (z i j)

def pl (l : M I k) : M I k →ₗ[k] k where
  toFun := proj l
  map_add' := by
    intro x y
    simp [proj,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp [proj,mul_assoc,Finset.mul_sum]

omit [IsAlgClosed k] in
theorem pl_eq (l z : M I k) : pl l z = proj l z := rfl

variable {σ : G F →* Equiv.Perm I}
theorem finitePart (p : ℕ) [Fact p.Prime] [CharP F p]
    (ho : IsOpen (σ.ker : Set (G F))) :
    ∃ L : IntermediateField F (B F), FiniteDimensional F L ∧
      (∀ z : L, IsSeparable F z.val) ∧ L.fixingSubgroup ≤ σ.ker := by
  obtain ⟨L,hL,hsub⟩ := (krullTopology_mem_nhds_one_iff F (B F) (σ.ker : Set (G F))).mp
    (ho.mem_nhds σ.ker.one_mem)
  let K := separableClosure F (B F)
  let T := L ⊓ K
  let a : T →ₐ[F] L := IntermediateField.inclusion inf_le_left
  refine ⟨T,FiniteDimensional.of_injective a.toLinearMap a.injective,
    fun z => mem_separableClosure_iff.mp z.property.2,?_⟩
  intro g hg
  apply hsub
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem K p x
  apply iterateFrobenius_inj (B F) p n
  rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg
  exact ⟨pow_mem hx _,hz ▸ z.property⟩

theorem lifts (L : IntermediateField F (B F)) (a : L →ₐ[F] B F) :
    ∃ g : G F, ∀ z : L, g z.val = a z := by
  let e := Normal.algHomEquivAut F (B F) (B F)
  refine ⟨e (a.liftNormal (B F)),?_⟩
  intro z
  have t := AlgHom.liftNormal_commutes a (B F) z
  have r := AlgHom.restrictNormal_commutes (a.liftNormal (B F)) (B F) z.val
  exact r.trans t
set_option maxHeartbeats 1800000 in
theorem separates (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (X : M I (B F)) (he : ∀ l, desc σ l → pl l X = 0) : X=0 := by
  classical
  obtain ⟨L,hL,hs,hsub⟩ := finitePart p ho
  let T := L →ₐ[F] B F
  letI : Fintype T := Fintype.ofFinite _
  choose l hl using lifts L
  have step {g h : G F} (e : ∀ z : L, g z.val = h z.val) : σ g = σ h := by
    rw [←inv_mul_eq_one, ←map_inv,←map_mul]
    apply hsub
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    rw [AlgEquiv.mul_apply, ←e ⟨x,hx⟩]
    exact AlgEquiv.symm_apply_apply g _
  ext i j
  let r := fun a : T => σ (l a)
  let f := fun (a : T) (z : L) => Matrix.single (r a i) (r a j) (a z)
  have hd (z : L) : desc σ (∑ a : T, f a z) := by
    constructor
    · intro u v
      rw [Matrix.sum_apply,←mem_separableClosure_iff]
      apply sum_mem
      intro a _
      simp only [f,Matrix.single_apply]
      split
      · rw [hl a z |>.symm]
        exact mem_separableClosure_iff.mpr ((hs z).map (l a).toAlgHom (l a).injective)
      · exact zero_mem _
    intro g u v
    let e := (AlgEquiv.refl : (↥L) ≃ₐ[F] (↥L)).arrowCongr g
    have hr (a : T) : r (e a) = σ g * r a := by
      unfold r
      rw [←map_mul]
      apply step
      intro t
      rw [AlgEquiv.mul_apply,hl,hl]
      rfl
    rw [Matrix.sum_apply,Matrix.sum_apply,map_sum,←Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro a _
    have he' : e a z = g (a z) := rfl
    simp [f,Matrix.single_apply,hr,he',Equiv.Perm.mul_apply,apply_ite g]
  have hz : ∑ a : T, X (r a i) (r a j) • a.toLinearMap = 0 := by
    ext z
    have h := he _ (hd z)
    rw [show pl (∑ a : T, f a z) X = pl X (∑ a : T, f a z) by
      simp only [pl_eq,proj,mul_comm],map_sum] at h
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,smul_eq_mul,
      LinearMap.zero_apply]
    rw [← h]
    apply Finset.sum_congr rfl
    intro a _
    simp [f,pl_eq,proj,Matrix.single_apply,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq',mul_ite,mul_comm]
  have e := Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap F L (B F))
    (fun a => X (r a i) (r a j)) hz L.val
  have er : r L.val = 1 := (step (h:=1) (hl L.val)).trans (map_one σ)
  rw [er] at e
  exact e
structure Chart (σ : G F →* Equiv.Perm I) (V : Submodule (B F) (M I (B F))) where
  J : Type
  fin : Fintype J
  l : J → M I (B F)
  hl : ∀ t, desc σ (l t)
  inj : ∀ x ∈ V, (∀ t, pl (l t) x = 0) → x = 0
  sur : ∀ c : J → B F, ∃ x ∈ V, ∀ t, pl (l t) x = c t


set_option maxHeartbeats 1200000 in
theorem charts (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (V : Submodule (B F) (M I (B F))) : Nonempty (Chart σ V) := by
  classical
  let A : Set (Module.Dual (B F) V) := {q | ∃ l, desc σ l ∧ (pl l).comp V.subtype = q}
  obtain ⟨T,hs,hsp,hi⟩ := exists_linearIndependent (B F) A
  letI := hi.finite
  letI : Fintype T := Fintype.ofFinite _
  choose l hl he using fun t : T => hs t.property
  let L : V →ₗ[B F] (T → B F) := LinearMap.pi (fun i : T => i.val)
  have step (x : V) (hx : L x = 0) : x = 0 := by
    apply Subtype.ext
    apply separates p ho
    intro y hy
    have st (q : Module.Dual (B F) V) (hq : q ∈ Submodule.span (B F) T) : q x = 0 := by
      induction hq using Submodule.span_induction with
      | mem q h => exact congrFun hx ⟨q,h⟩
      | zero => rfl
      | add a b _ _ ha hb => rw [LinearMap.add_apply,ha,hb,add_zero]
      | smul a b _ hb => rw [LinearMap.smul_apply,hb,smul_zero]
    exact st ((pl y).comp V.subtype) (by rw [hsp];exact Submodule.subset_span ⟨y,hy,rfl⟩)
  have hin : Function.Injective L := (injective_iff_map_eq_zero L).mpr step
  have eq := LinearMap.finrank_le_finrank_of_injective hin
  have le := hi.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq] at le
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm eq (by rw [Module.finrank_pi]; exact le))).mp hin
  have ll (x : V) (t : T) : pl (l t) x.val = L x t := LinearMap.congr_fun (he t) x
  refine ⟨⟨T,inferInstance,l,hl,?_,?_⟩⟩
  · intro x hx h
    exact congrArg Subtype.val (step ⟨x,hx⟩ (funext fun t => (ll ⟨x,hx⟩ t).symm.trans (h t)))
  · intro c
    obtain ⟨x,hx⟩ := sur c
    exact ⟨x,x.property,fun t => (ll x t).trans (congrFun hx t)⟩
abbrev scF (F : Type) [Field F] := separableClosure F (B F)

theorem sreg (z : M I (B F)) : sep F z ↔ ∀ i j, z i j ∈ scF F :=
  forall_congr' fun _ => forall_congr' fun _ => mem_separableClosure_iff.symm

theorem sone : sep F (1 : M I (B F)) := by
  rw [sreg]
  intro i j
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

theorem sprod {x y : M I (B F)} (hx : sep F x) (hy : sep F y) : sep F (x*y) := by
  rw [sreg] at hx hy ⊢
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun a _ => mul_mem (hx _ _) (hy _ _)

theorem sdif {x : U I (B F)} (hx : sep F x.val) : sep F (dif x) := by
  rw [sreg] at hx ⊢
  exact fun i j => sub_mem (hx _ _) ((sreg _).mp sone i j)

theorem spart {x : M I (B F)} (hx : sep F x) (w : I → ℤ) (d : ℕ) : sep F (part w d x) := by
  rw [sreg] at hx ⊢
  intro i j
  simp only [part,Matrix.of_apply]
  split
  · exact hx i j
  · exact zero_mem _

theorem spl {l x : M I (B F)} (hl : sep F l) (hx : sep F x) : pl l x ∈ scF F := by
  rw [sreg] at hl hx
  exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (hx i j) (hl i j)

theorem sepHigh (p : ℕ) [Fact p.Prime] [CharP F p] (x : B F) :
    ∀ᶠ n in atTop, iterateFrobenius (B F) p n x ∈ scF F := by
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem (scF F) p x
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [iterateFrobenius_def,pow_add,pow_mul,←hz]
  exact pow_mem z.property _

theorem dif_mp {R : Type} [Field R] (e : k →+* R) (x : U I k) :
    dif (ICv.mp e x) = e.mapMatrix (dif x) := by
  rw [dif,dif,map_sub,map_one];rfl

theorem lead_mp {R : Type} [Field R] (e : k →+* R) (x : U I k) (w : I → ℤ) (d : ℕ) :
    lead w d (ICv.mp e x) = e.mapMatrix (lead w d x) := by
  ext i j
  simp [lead,part,dif_mp, RingHom.mapMatrix_apply, apply_ite e]

theorem depth.mp {R : Type} [Field R] (e : k →+* R) (hx : depth w d x) :
    depth w d (ICv.mp e x) := by
  intro i j h
  rw [dif_mp]
  exact (congrArg e (hx i j h)).trans (map_zero _)

theorem powerSep {H : Subgroup (U I (B F))} (hg : Graded w H)
    {x : U I (B F)} (hx : x ∈ H) (dx : depth w d x) (hd : 0 < d)
    (hp : ∀ m, ¬ d ∣ m → lead w m x = 0) (hs : sep F x.val)
    {c : B F} (hc : c ∈ scF F) :
    ∃ y ∈ H, depth w d y ∧ sep F y.val ∧ lead w d y = c • lead w d x := by
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  obtain ⟨y,hy,dy,e⟩ := hg.dilate hx dx hd t
  refine ⟨_,hy,dy,?_,e d⟩
  rw [sreg]
  intro i j
  suffices b : dif y i j ∈ scF F by
    simpa [dif] using add_mem b ((sreg _).mp sone i j)
  by_cases h : w i-w j < d
  · rw [dy i j h];exact zero_mem _
  let m := (w i-w j).toNat
  have he : w i-w j = (m:ℤ) := by unfold m;omega
  have l : lead w m y i j = dif y i j := by simp [lead,part,he]
  rw [←l,e]
  by_cases b : d ∣ m
  · obtain ⟨a,ha⟩ := b
    rw [Matrix.smul_apply,smul_eq_mul,ha,pow_mul]
    exact mul_mem (pow_mem hc _) ((sreg _).mp (spart (sdif hs) _ _) _ _)
  · rw [hp _ b,smul_zero];exact zero_mem _
section
variable {J : Type} [Fintype J]
theorem solveSep (a : J → J → B F) (ha : ∀ i j, a i j ∈ scF F)
    (hi : LinearIndependent (B F) a) (b : J → B F) (hb : ∀ i, b i ∈ scF F) :
    ∃ c : J → B F, (∀ i, c i ∈ scF F) ∧ ∀ t, ∑ i, c i * a i t = b t := by
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hi) b
  let K := scF F
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K (B F))
    (LinearMap.ker_eq_bot.mpr (algebraMap K (B F)).injective)
  let l := (Algebra.linearMap K (B F)).comp q
  have me (x z : B F) (h : z ∈ K) : l (x*z)=l x*z := by
    let v : K := ⟨z,h⟩
    rw [mul_comm, mul_comm _ z]
    exact l.map_smul v x
  refine ⟨l ∘ u,fun i => (q (u i)).property,fun t => ?_⟩
  have e : ∑ i, u i * a i t = b t := by
    simpa [Fintype.linearCombination_apply,Finset.sum_apply] using congrFun hu t
  have hlt : l (b t) = b t := congrArg (Algebra.linearMap K (B F))
    (LinearMap.congr_fun hq (⟨b t,hb t⟩ : K))
  conv_rhs => rw [←hlt,←e,map_sum]
  exact Finset.sum_congr rfl fun i _ => (me _ _ (ha i t)).symm

lemma frob_ind (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ)
    (b : J → M I (B F)) (hi : LinearIndependent (B F) b) :
    LinearIndependent (B F) ((iterateFrobenius (B F) p n).mapMatrix ∘ b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  let f := iterateFrobenius (B F) p n
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (u i)
    (show 0 < p ^ n from pow_pos (Fact.out : p.Prime).pos _)
  have e : f ∘ v = u := funext hv
  have h : lin b v = 0 := by
    have he : f.mapMatrix (lin b v) = 0 := by
      rw [lin_mp,e]
      exact hu
    ext i j
    apply f.injective
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun x : M I (B F) => x i j) he
  rw [←e]
  intro i
  rw [Function.comp_apply,Fintype.linearIndependent_iff.mp hi v h i,map_zero]

theorem Chart.ind {V : Submodule (B F) (M I (B F))} (C : Chart σ V)
    {b : J → M I (B F)} (hb : ∀ i, b i ∈ V) (hi : LinearIndependent (B F) b) :
    LinearIndependent (B F) (fun i t => pl (C.l t) (b i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  apply C.inj _ (sum_mem fun i _ => V.smul_mem _ (hb i))
  intro t
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,map_sum,map_smul] using congrFun hc t
end
variable {S : Set (MvPolynomial (ICv.Z I) ℤ)}
variable {H₀ : Subgroup (U I (B F))}
variable (hs : ∀ g, g ∈ H₀ ↔ ICv.good S g)
variable (p : ℕ) [Fact p.Prime] [CharP F p]
variable {hg₀ : Graded w H₀}

lemma sep_sum (hd : 0 < d) {J : Type} [Fintype J] (b : J → M I (B F))
    (hb : ∀ i, ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧ lead w d x = b i) :
    ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧ lead w d x = ∑ i, b i := by
  apply Finset.sum_induction b (fun r => ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧ lead w d x = r)
  · rintro _ _ ⟨x,hx,dx,sx,rfl⟩ ⟨y,hy,dy,sy,rfl⟩
    exact ⟨_,H₀.mul_mem hx hy,dx.mul dy,sprod sx sy,lead_mul dx dy (by omega)⟩
  · exact ⟨1,H₀.one_mem,depth.one _ _,sone,lead_one _ _⟩
  · exact fun i _ => hb i

include hs p in
set_option maxHeartbeats 2600000 in
lemma sepLift (hd : 0 < d) (C : Chart σ (hg₀.layer d hd))
    (v : C.J → B F) (hv : ∀ i, v i ∈ scF F) :
    ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧ ∀ i, pl (C.l i) (lead w d x) = v i := by
  classical
  letI := C.fin
  have ini (i : C.J) : ∃ x ∈ H₀, depth w d x ∧ (∀ m, ¬d ∣ m → lead w m x = 0) ∧
      ∀ j, pl (C.l j) (lead w d x) = if i=j then 1 else 0 := by
    obtain ⟨z,⟨x,hx,dx,rfl⟩,hz⟩ := C.sur (fun j => if i=j then 1 else 0)
    obtain ⟨y,hy,dy,ey,py⟩ := allPure hg₀ p d hd x hx dx
    exact ⟨y,hy,dy,py,fun j => by rw [ey,hz]⟩
  choose x hx dx px ex using ini
  have hi : LinearIndependent (B F) (fun i => lead w d (x i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have e := congrArg (pl (C.l j)) hc
    simpa [map_sum,map_smul,ex,mul_ite] using e
  have ev : ∀ᶠ n in atTop, ∀ i, ∀ a b, iterateFrobenius (B F) p n ((x i).val a b) ∈ scF F :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => sepHigh p _
  obtain ⟨n,hn⟩ := ev.exists
  let f := iterateFrobenius (B F) p n
  let y := fun i => ICv.mp f (x i)
  have hy (i) : y i ∈ H₀ := (hs _).mpr (ICv.go f ((hs _).mp (hx i)))
  have dy (i) : depth w d (y i) := (dx i).mp f
  have sy (i) : sep F (y i).val := (sreg _).mpr (hn i)
  have py (i m) (hm : ¬ d ∣ m) : lead w m (y i) = 0 := by
    rw [show y i = _ from rfl,lead_mp,px _ _ hm,map_zero]
  let b := fun i => lead w d (y i)
  have ib : LinearIndependent (B F) b := by
    have be : b = f.mapMatrix ∘ (fun i => lead w d (x i)) := funext fun i => lead_mp f _ w d
    rw [be]
    exact frob_ind p n _ hi
  have cb := C.ind (b:=b) (fun i => ⟨y i,hy i,dy i,rfl⟩) ib
  obtain ⟨a,sa,ha⟩ := solveSep _ (fun i j => spl (C.hl j).1 (spart (sdif (sy i)) w d)) cb v hv
  obtain ⟨z,hz,dz,sz,ez⟩ := sep_sum hd (fun i => a i • b i)
    (fun i => powerSep hg₀ (hy i) (dy i) hd (py i) (sy i) (sa i))
  refine ⟨z,hz,dz,sz,fun i => ?_⟩
  rw [ez,map_sum]
  simpa only [map_smul,smul_eq_mul,b,lead] using ha i
section
variable (C : ∀ m, (hm : 0 < m) → Chart σ (hg₀.layer m hm))
  {x y : U I (B F)}
def normed (d : ℕ) (x : U I (B F)) :=
  ∀ m (hm : 0 < m), d < m → ∀ j, pl ((C m hm).l j) (lead w m x) = 0

lemma high (w : I → ℤ) (a : ℕ) (ha : bound w < a) (x : U I k) : lead w a x = 0 := by
  ext i j
  have h := upper w i j
  simp [lead,part,show w i - w j ≠ (a:ℤ) by omega]

include hs p in
lemma normalize (hd : 0 < d) (v : (C d hd).J → B F) (hv : ∀ i, v i ∈ scF F) :
    ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧
      (∀ i, pl ((C d hd).l i) (lead w d x) = v i) ∧ normed C d x := by
  have stage (a : ℕ) : ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧
      (∀ i, pl ((C d hd).l i) (lead w d x) = v i) ∧
      ∀ m (hm : 0 < m), d < m → m < a → ∀ i, pl ((C m hm).l i) (lead w m x) = 0 := by
    induction a with
    | zero =>
      obtain ⟨x,hx,dx,sx,e⟩ := sepLift hs p hd (C d hd) v hv
      exact ⟨x,hx,dx,sx,e,fun _ _ _ h => by omega⟩
    | succ a ih =>
      obtain ⟨x,hx,dx,sx,e,h⟩ := ih
      by_cases ha : d < a
      · have pe := hd.trans ha
        let u := fun i => -pl ((C a pe).l i) (lead w a x)
        have su : ∀ i, u i ∈ scF F := fun i =>
          neg_mem (spl ((C a pe).hl i).1 (spart (sdif sx) w a))
        obtain ⟨y,hy,dy,sy,ey⟩ := sepLift hs p pe (C a pe) u su
        have low (m) (hm : m < a) : lead w m (x*y) = lead w m x := by
          rw [lead_mul dx dy (by omega),dy.part hm,add_zero]
        refine ⟨_,H₀.mul_mem hx hy,dx.mul (dy.mono ha.le),sprod sx sy,
          fun i => by rw [low d ha,e],?_⟩
        intro m hm ht hma i
        by_cases em : m = a
        · subst m
          rw [lead_mul dx dy (by omega),map_add,ey]
          exact add_neg_cancel _
        · rw [low m (by omega),h _ _ ht (by omega)]
      · exact ⟨x,hx,dx,sx,e,fun _ _ ht h' => by omega⟩
  obtain ⟨x,hx,dx,sx,e,h⟩ := stage (bound w+1)
  refine ⟨_,hx,dx,sx,e,fun m hm ht i => ?_⟩
  by_cases ha : bound w < m
  · rw [high w m ha,map_zero]
  · exact h _ _ ht (by omega) i

lemma normed.unique (hd : 0 < d) (hx : x ∈ H₀) (hy : y ∈ H₀)
    (dx : depth w d x) (dy : depth w d y)
    (nx : normed C d x) (ny : normed C d y)
    (he : ∀ i, pl ((C d hd).l i) (lead w d x) = pl ((C d hd).l i) (lead w d y)) :
    x = y := by
  have st (m : ℕ) (h : d ≤ m) : depth w m (x*y⁻¹) := by
    induction m,h using Nat.le_induction with
    | base => exact dx.mul (dy.inv hd)
    | succ m hm ih =>
      have hp := hd.trans_le hm
      apply ih.next
      apply (C m hp).inj _ ⟨_,H₀.mul_mem hx (H₀.inv_mem hy),ih,rfl⟩
      intro i
      have eq : lead w m (x*y⁻¹) + lead w m y = lead w m x := by
        rw [←lead_mul ih dy (by omega),inv_mul_cancel_right]
      rw [eq_sub_of_add_eq eq,map_sub,sub_eq_zero]
      rcases hm.eq_or_lt with rfl|ht
      · exact he _
      · rw [nx _ _ ht,ny _ _ ht]
  exact mul_inv_eq_one.mp ((st (bound w+d+1) (by omega)).finish (by omega))

include p in
lemma normed.supp (hd : 0 < d) (hx : x ∈ H₀) (dx : depth w d x) (nx : normed C d x) :
    ∀ m, ¬ d ∣ m → lead w m x = 0 := by
  apply tidySupp hg₀ p hx dx hd (fun a ha => allPure hg₀ p _ (hd.trans ha))
  intro m hm y hy dy ey
  have ht := hd.trans hm
  exact (C m ht).inj _ ⟨y,hy,dy,ey⟩ (nx m ht hm)
end
end
section
theorem dg {J : Type} [Fintype J] (u : I → J → ℤ) (b : J → ℤ)
    (ht : ∀ t : J → kˣ, ∃ g ∈ H, g.val = Matrix.diagonal (fun i => (∏ j, t j ^ u i j).val))
    (s : kˣ) :
    ∃ g ∈ H, g.val = Matrix.diagonal (fun i => (s ^ ∑ j, u i j * b j).val) := by
  obtain ⟨g,hg,e⟩ := ht (fun j => s ^ b j)
  refine ⟨_,hg,?_⟩
  rw [e]
  congr 1
  funext i
  apply congrArg Units.val
  simp only [←zpow_mul, show ∀ j, b j * u i j = u i j * b j from fun j => mul_comm _ _]
  classical
  generalize (Finset.univ : Finset J) = T
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,zpow_add,ih]

def tor (w : I → ℤ) (s : kˣ) := Matrix.diagonal fun i => (s ^ w i).val

lemma twistDeg {s : kˣ} (h : y.val = tor w s) (i j : I) :
    dif (y*x*y⁻¹) i j = (s^(w i-w j)).val * dif x i j := by
  have e : dif (y*x*y⁻¹)*y.val = y.val * dif x := by
    simp only [dif,Units.val_mul,Units.val_inv_eq_inv_val,sub_mul,mul_sub,one_mul,mul_one,
      mul_assoc,show (y⁻¹).val * y.val = 1 from y.inv_val]
  rw [h,tor] at e
  have a := congrArg (fun z : M I k => z i j) e
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at a
  apply mul_right_cancel₀ (s^w j).ne_zero
  rw [a,zpow_sub,Units.val_mul]
  have t := (s^w j).inv_val
  change (s ^ w i).val * dif x i j =
    (s ^ w i).val * (s ^ w j).inv * dif x i j * (s ^ w j).val
  linear_combination -((s ^ w i).val * dif x i j) * t

lemma graded (ht : ∀ s : kˣ, ∃ g ∈ H, g.val = tor w s) : Graded w H := by
  constructor
  intro x hx dx t
  by_cases h : t = 0
  · subst t
    refine ⟨_,H.one_mem,depth.one w 1,fun a => ?_⟩
    rw [lead_one]
    by_cases e : a = 0
    · rw [e,dx.part (by decide),smul_zero]
    · rw [zero_pow e,zero_smul]
  let s : kˣ := Units.mk0 t h
  obtain ⟨y,hy,he⟩ := ht s
  refine ⟨y*x*y⁻¹,H.mul_mem (H.mul_mem hy hx) (H.inv_mem hy),?_,?_⟩
  · intro i j l
    rw [twistDeg he,dx i j l,mul_zero]
  intro a
  ext i j
  simp only [lead,part,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,twistDeg he]
  split
  next e => rw [e,zpow_natCast,Units.val_pow_eq_pow_val];rfl
  next => rw [mul_zero]
end
variable {σ : G F →* Equiv.Perm I}
def equivM (σ : G F →* Equiv.Perm I) (g : G F) (x y : M I (B F)) :=
  ∀ i j, y (σ g i) (σ g j) = g (x i j)

theorem equivM.one (σ : G F →* Equiv.Perm I) (g : G F) : equivM σ g 1 1 := by
  intro i j
  simp [Matrix.one_apply,apply_ite g]

theorem equivM.sub {g : G F} {x y u v : M I (B F)} (h : equivM σ g x y) (h' : equivM σ g u v) :
    equivM σ g (x-u) (y-v) := by
  intro i j;rw [Matrix.sub_apply,Matrix.sub_apply,h,h',map_sub]

theorem equivM.part {g : G F} {x y : M I (B F)} (h : equivM σ g x y)
    (hw : ∀ i, w (σ g i) = w i) (d : ℕ) : equivM σ g (RadA.part w d x) (RadA.part w d y) := by
  intro i j
  simp [RadA.part,hw,h i j,apply_ite g]

theorem equivM.depth {g : G F} {x y : U I (B F)} (h : equivM σ g x.val y.val)
    (hw : ∀ i, w (σ g i) = w i) (dx : RadA.depth w d x) : RadA.depth w d y := by
  intro i j hi
  obtain ⟨i,rfl⟩ := (σ g).surjective i
  obtain ⟨j,rfl⟩ := (σ g).surjective j
  rw [hw,hw] at hi
  rw [dif,(h.sub (equivM.one σ g)) i j]
  exact (congrArg g (dx i j hi)).trans (map_zero _)

theorem equivM.pl {g : G F} {x y l : M I (B F)} (h : equivM σ g x y) (hl : desc σ l) :
    RadA.pl l y = g (RadA.pl l x) := by
  simp only [pl_eq,proj,map_sum]
  rw [←Equiv.sum_comp (σ g)]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Equiv.sum_comp (σ g)]
  exact Finset.sum_congr rfl fun j _ => by rw [h i j,hl.2 g i j,map_mul]

theorem fix_eq (x : M I (B F)) :
    fixM (fun _ => 1) σ x ↔ desc σ x := by
  simp only [fixM,desc,sep,twist_eq,Units.val_one,show (1 : U I (B F)).inv = 1 from rfl,one_mul,mul_one]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h g i j
    simpa using (congrArg (fun z : M I (B F) => z (σ g i) (σ g j)) (h g)).symm
  · intro h g
    ext i j
    simpa using (h g ((σ g)⁻¹ i) ((σ g)⁻¹ j)).symm

variable {S : Set (MvPolynomial (ICv.Z I) ℤ)}
variable {H₀ : Subgroup (U I (B F))}
variable (hs : ∀ g, g ∈ H₀ ↔ ICv.good S g)
variable (p : ℕ) [Fact p.Prime] [CharP F p]
variable {hg₀ : Graded w H₀}
variable (hw : ∀ g i, w (σ g i) = w i)
variable (hp : ∀ g : G F, ∀ x ∈ H₀, ∃ y∈H₀, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
variable (C : ∀ m, (hm : 0 < m) → Chart σ (hg₀.layer m hm))
include hw hp hs p in
theorem rationalLift (hd : 0 < d) (v : (C d hd).J → F) :
    ∃ x ∈ H₀, depth w d x ∧ desc σ x.val ∧
        (∀ i, pl ((C d hd).l i) (lead w d x) = algebraMap F (B F) (v i)) ∧
        (∀ m, ¬ d ∣ m → lead w m x = 0) ∧ normed C d x := by
  obtain ⟨x,hx,dx,sx,ex,nx⟩ := normalize hs p C hd (fun i => algebraMap F (B F) (v i))
    (fun i => (scF F).algebraMap_mem _)
  refine ⟨_,hx,dx,⟨sx,?_⟩,ex,normed.supp p C hd hx dx nx,nx⟩
  intro g
  let u := ICv.mp g.toRingEquiv.toRingHom x
  obtain ⟨y,hy,ey⟩ := hp g u ((hs _).mpr (ICv.go _ ((hs _).mp hx)))
  have e : equivM σ g x.val y.val := ey
  have epl (m) (hm : 0 < m) (i) : pl ((C m hm).l i) (lead w m y) =
      g (pl ((C m hm).l i) (lead w m x)) :=
    ((e.sub (equivM.one σ g)).part (hw g) m).pl ((C m hm).hl i)
  have ny : normed C d y := by
    intro m hm h i
    rw [epl,nx m hm h,map_zero]
  have eq : x = y := normed.unique C hd hx hy dx (e.depth (hw g) dx) nx ny (by
    intro i
    rw [epl,ex,AlgEquiv.commutes])
  subst y
  exact e
section
variable (V : Place F → ValuationSubring (B F))
abbrev Scalars := ∀ v, E (V v)
def damp (u : Place F → F) :=
  (∀ v, u v ≠ 0 ∧ emb (V v) (u v) ∈ O (V v)) ∧ ∀ᶠ v in cofinite, u v = 1
def bd (u : Place F → F) (x : Scalars V) := ∀ v, emb (V v) (u v) * x v ∈ O (V v)
def base (x : Scalars V) := (∀ v, x v ∈ closure (Set.range (emb (V v)))) ∧
  ∀ᶠ v in cofinite, x v ∈ O (V v)
variable {V} {s u : Place F → F} {x : Scalars V}

theorem damp.mul (h : damp V s) (g : damp V u) : damp V (s*u) := by
  constructor
  · intro v
    rw [Pi.mul_apply,map_mul]
    exact ⟨mul_ne_zero (h.1 v).1 (g.1 v).1,mul_mem (h.1 v).2 (g.1 v).2⟩
  filter_upwards [h.2,g.2] with v hv gv
  rw [Pi.mul_apply,hv,gv,one_mul]

theorem bd.mul (h : bd V s x) (g : damp V u) : bd V (u*s) x := by
  intro v
  rw [Pi.mul_apply,map_mul,mul_assoc]
  exact mul_mem (g.1 v).2 (h v)

theorem damp.unit (V : Place F → ValuationSubring (B F)) : damp V 1 :=
  ⟨fun v => ⟨one_ne_zero,by rw [Pi.one_apply,map_one];exact one_mem _⟩,Eventually.of_forall fun _ => rfl⟩

lemma joinBd {J : Type} [Finite J] (P : J → (Place F → F) → Prop)
    (he : ∀ i, ∃ u, damp V u ∧ P i u)
    (hm : ∀ i u s, damp V s → P i u → P i (s*u)) :
    ∃ u, damp V u ∧ ∀ i, P i u := by
  classical
  letI := Fintype.ofFinite J
  suffices hh : ∀ T : Finset J, ∃ u, damp V u ∧ ∀ i∈T, P i u by simpa using hh Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨1,damp.unit _,by simp⟩
  | insert a t _ ih =>
    obtain ⟨u,hu,pu⟩ := ih
    obtain ⟨s,hs,ps⟩ := he a
    refine ⟨s*u,hs.mul hu,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|h
    · rw [mul_comm];exact hm _ _ _ hu ps
    · exact hm _ _ _ hs (pu _ h)

variable (V) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)

include hv in
theorem bounded (x : Scalars V) (he : ∀ᶠ v in cofinite, x v ∈ O (V v)) :
    ∃ s, damp V s ∧ bd V s x := by
  classical
  have h (v) : ∃ a : F, a ≠ 0 ∧ emb (V v) a ∈ O (V v) ∧
      emb (V v) a * x v ∈ O (V v) ∧ (x v ∈ O (V v) → a=1) := by
    by_cases e : x v ∈ O (V v)
    · exact ⟨1,one_ne_zero,by rw [map_one];exact one_mem _,by rw [map_one,one_mul];exact e,fun _ => rfl⟩
    obtain ⟨a,ha,h⟩ := TMA.clear v (V v) (hv v) (x v)
    exact ⟨a.val,fun t => ha (Subtype.ext t),(memV _ _ (hv v) _).mpr a.property,h,fun t => (e t).elim⟩
  choose a ha hb hc hd using h
  exact ⟨a,⟨fun v => ⟨ha v,hb v⟩,he.mono hd⟩,hc⟩

lemma embedI (v : Place F) (r : F) : embedLocal v r ∈ LocalIntegers v ↔ r ∈ v.val := by
  change Valued.v (embedLocal v r) ≤ 1 ↔ _
  rw [localValue,v.val.valuation_le_one_iff]

variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]

def adjusts (s : Place F → F) :=
  ∀ x : Scalars V, base V x → ∃ r : F, bd V s (fun v => x v - emb (V v) r)

lemma adjusts.mul (h : adjusts V s) (g : damp V u) : adjusts V (u*s) := by
  intro x hx
  obtain ⟨r,hr⟩ := h x hx
  exact ⟨r,hr.mul g⟩

include K hv in
theorem additive : ∃ s, damp V s ∧ adjusts V s := by
  classical
  obtain ⟨T,hT,cov⟩ := GRPeriods.finite_additive_reps (F:=F) K
  letI := hT.fintype
  choose a ha hz using fun (b : T) (v : Place F) => GRPeriods.local_approx_integral v (b.val v)
  have ex (b : T) : ∃ s, damp V s ∧ bd V s (fun v => emb (V v) (a b v)) := by
    apply bounded V hv
    filter_upwards [b.val.property] with v hv'
    rw [hz b v hv',map_zero]
    exact zero_mem _
  obtain ⟨s,hs,hb⟩ := joinBd (fun b u => bd V u (fun v => emb (V v) (a b v))) ex
    (fun _ _ _ hu hy => hy.mul hu)
  refine ⟨s,hs,fun x hx => ?_⟩
  have ap (v) : ∃ r : F, x v - emb (V v) r ∈ O (V v) ∧ (x v ∈ O (V v) → r=0) := by
    by_cases h : x v ∈ O (V v)
    · exact ⟨0,by rwa [map_zero,sub_zero],fun _ => rfl⟩
    have ho : IsOpen {y | x v-y ∈ O (V v)} :=
      (Valued.isOpen_valuationSubring _).preimage (continuous_const.sub continuous_id)
    obtain ⟨y,hy,r,rfl⟩ := mem_closure_iff.mp (hx.1 v) _ ho
      (show x v - x v ∈ O (V v) by rw [sub_self];exact zero_mem _)
    exact ⟨r,hy,fun t => (h t).elim⟩
  choose r hr hr0 using ap
  let z : Adeles F := ⟨fun v => embedLocal v (r v),by
    filter_upwards [hx.2] with v e
    rw [hr0 v e,map_zero];exact zero_mem _⟩
  obtain ⟨c,b,hb',he⟩ := cov z
  let u : T := ⟨b,hb'⟩
  refine ⟨c,fun v => ?_⟩
  have h : embedLocal v (r v) - embedLocal v c - b v ∈ LocalIntegers v := he v
  have h' : embedLocal v (r v - c - a u v) ∈ LocalIntegers v := by
    rw [map_sub,map_sub]
    convert add_mem h (ha u v) using 1
    show _ = _ - b v + (b v - _)
    abel
  have h'' := (memV v _ (hv v) _).mpr ((embedI v _).mp h')
  rw [map_sub,map_sub] at h''
  have h3 := add_mem (mul_mem (hs.1 v).2 (add_mem (hr v) h'')) (hb u v)
  convert h3 using 1
  ring
def matrixBd (s : Place F → F) (x : M I (B F)) :=
  ∀ i j, bd V s (fun v => coeV (V v) (x i j))

include hv K in
theorem matricesBd {J : Type} [Finite J] (Y : J → M I (B F)) :
    ∃ u, damp V u ∧ ∀ i, matrixBd V u (Y i) := by
  let a := fun t : J × I × I => fun v => coeV (V v) (Y t.1 t.2.1 t.2.2)
  have e (t) : ∃ u, damp V u ∧ bd V u (a t) :=
    bounded V hv _ ((eReg K V hv (Y t.1)).mono fun v h => h t.2.1 t.2.2)
  obtain ⟨u,hu,h⟩ := joinBd (fun t u => bd V u (a t)) e (fun _ _ _ g h => h.mul g)
  exact ⟨u,hu,fun i j l => h (i,j,l)⟩

open Classical in
def fullBd (s : Place F → F) :=
  ∀ d (hd : 0 < d), d ≤ bound w →
    ∀ i : (C d hd).J, ∃ x ∈ H₀, depth w d x ∧ desc σ x.val ∧
      (∀ j, pl ((C d hd).l j) (lead w d x) = if i=j then 1 else 0) ∧
      (∀ m, ¬ d ∣ m → lead w m x = 0) ∧ normed C d x ∧ matrixBd V s (dif x)

include hv K p hw hp hs in
lemma common :
    ∃ u, damp V u ∧ adjusts V u ∧ fullBd C V u := by
  classical
  let P := fun (d : Fin (bound w+1)) (s : Place F → F) =>
    ∀ hd : 0 < d.val, ∀ i : (C d.val hd).J, ∃ x ∈ H₀, depth w d.val x ∧ desc σ x.val ∧
      (∀ j, pl ((C d.val hd).l j) (lead w d.val x) = if i=j then 1 else 0) ∧
      (∀ m, ¬ d.val ∣ m → lead w m x = 0) ∧ normed C d.val x ∧ matrixBd V s (dif x)
  have e (d) : ∃ s, damp V s ∧ P d s := by
    by_cases hd : 0 < d.val
    · letI := (C d.val hd).fin
      choose x hx dx ex tx px nx using fun i : (C d.val hd).J =>
        rationalLift hs p hw hp C hd (fun j => if i=j then 1 else 0)
      obtain ⟨u,hu,he⟩ := matricesBd V hv K (fun i => dif (x i))
      refine ⟨u,hu,fun _ i => ⟨_,hx i,dx i,ex i,?_,px i,nx i,he i⟩⟩
      intro j
      simp [tx, apply_ite (algebraMap F (B F))]
    · exact ⟨1,damp.unit _,fun h => (hd h).elim⟩
  obtain ⟨s,hs',he⟩ := joinBd P e (by
    intro d u s ha h hd i
    obtain ⟨x,hx,dx,sx,ex,px,nx,tx⟩ := h hd i
    exact ⟨x,hx,dx,sx,ex,px,nx,fun j k => (tx j k).mul ha⟩)
  obtain ⟨a,ha,hb⟩ := additive V hv K
  refine ⟨s*a,hs'.mul ha,hb.mul V hs',?_⟩
  rw [mul_comm]
  intro d hd h i
  obtain ⟨x,hx,dx,sx,ex,px,nx,tx⟩ := he ⟨d,by omega⟩ hd i
  exact ⟨x,hx,dx,sx,ex,px,nx,fun j k => (tx j k).mul ha⟩
end
section
variable {R T : Type} [CommRing R] [CommRing T]
def dd (x : ICv.G I R) := x.val - 1
def ll (w : I → ℤ) (d : ℕ) (x : ICv.G I R) : M I R :=
  Matrix.of fun i j => if w i-w j = (d:ℤ) then dd x i j else 0
def evl (l : M I R) (w : I → ℤ) (d : ℕ) (x : ICv.G I R) :=
  ∑ i, ∑ j, ll w d x i j * l i j
theorem ddmap (e : R →+* T) (x : ICv.G I R) (i j : I) :
    e (dd x i j) = dd (ICv.mp e x) i j := by
  exact congrArg (fun z : M I T => z i j)
    (show e.mapMatrix (dd x) = dd (ICv.mp e x) by rw [dd,dd,map_sub,map_one];rfl)
theorem llmap (e : R →+* T) (x : ICv.G I R) (w : I → ℤ) (d : ℕ) (i j : I) :
    e (ll w d x i j) = ll w d (ICv.mp e x) i j := by
  simp [ll,apply_ite e,ddmap]
theorem evlmap (e : R →+* T) (x : ICv.G I R) (w : I → ℤ) (d : ℕ) (l : M I R) :
    e (evl l w d x) = evl (e.mapMatrix l) w d (ICv.mp e x) := by
  simp only [evl,map_sum,map_mul,llmap,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem spPoint (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let t : A ⧸ m →ₐ[k] k := IsAlgClosed.lift
  exact ⟨t.comp (Ideal.Quotient.mkₐ k m)⟩

include hs in
set_option maxHeartbeats 1700000 in
lemma extendInj {E' : Type} [Field E'] (e : B F →+* E') (hd : 0 < d)
    (U : Chart σ (hg₀.layer d hd)) (x : ICv.G I E') (hx : ICv.good S x) (dx : depth w d x)
    (hz : ∀ i, pl (e.mapMatrix (U.l i)) (lead w d x) = 0) : depth w (d+1) x := by
  classical
  apply dx.next
  ext i j
  by_contra h
  have ne : lead w d x i j ≠ 0 := h
  letI := e.toAlgebra
  let D := insert (lead w d x i j)⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin (B F) D
  haveI : Algebra.FiniteType (B F) A := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range _).insert _)
  let a := A.val.toRingHom
  have ai : Function.Injective a := Subtype.val_injective
  obtain ⟨y,hy⟩ := ICv.lift A x (fun t => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self t)))
  have cy : ICv.good S y := fun f hf => ai (by rw [ICv.evmap,hy,hx _ hf,map_zero])
  obtain ⟨q⟩ := spPoint (B F) A
  let b := q.toRingHom
  have gy := (hs _).mpr (ICv.go b cy)
  have dy : depth w d (ICv.mp b y) := by
    intro i j h
    have l : dd y i j = 0 := ai (by rw [ddmap,show ICv.mp a y = x from hy,map_zero];exact dx i j h)
    change dd (ICv.mp b y) i j = 0
    rw [←ddmap,l,map_zero]
  have he : lead w d (ICv.mp b y) = 0 := by
    refine U.inj _ ⟨_,gy,dy,rfl⟩ ?_
    intro t
    let l := (algebraMap (B F) A).mapMatrix (U.l t)
    have l' : a.mapMatrix l = e.mapMatrix (U.l t) := rfl
    have l'' : b.mapMatrix l = U.l t := Matrix.ext fun i j => q.commutes (U.l t i j)
    have z : evl l w d y = 0 := ai (by
      rw [evlmap,show ICv.mp a y = x from hy,l',map_zero];exact hz t)
    change evl (U.l t) w d (ICv.mp b y) = 0
    rw [←l'',←evlmap,z,map_zero]
  let r : A := ⟨_,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have u : ll w d y i j * r = 1 := ai (by
    rw [map_mul,llmap,show ICv.mp a y = x from hy,map_one];exact mul_inv_cancel₀ ne)
  have b' : ll w d (ICv.mp b y) i j = 0 := congrArg (fun z : M I (B F) => z i j) he
  have z := congrArg b u
  rw [map_mul,llmap,b',zero_mul,map_one] at z
  exact zero_ne_one z
end
section
include p in
lemma unipow {R : Type} [Field R] [CharP R p] {x : U I R} (hx : depth w 1 x) :
    x ^ (p ^ bound w) = 1 := by
  rcases isEmpty_or_nonempty I with he|he
  · apply Units.ext;ext i;exact isEmptyElim i
  letI := CharP.of_ringHom_of_ne_zero (algebraMap R (M I R)) p (Fact.out : p.Prime).ne_zero
  have h : bound w < p ^ bound w :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  apply Units.ext
  have frob := add_pow_expChar_pow_of_commute p (bound w) (Commute.one_right (dif x))
  rw [Units.val_pow_eq_pow_val, show x.val = dif x + 1 from (sub_add_cancel _ _).symm,
    frob,(up.pow hx _).finish h,one_pow,zero_add]
  rfl

variable {R : Type} [Field R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [IsTopologicalDivisionRing R] {O₀ : ValuationSubring R}
include p in
lemma pairInt [CharP R p] {x : U I R} (hx : depth w 1 x) (hi : reg O₀ (dif x)) :
    intPair O₀ x := by
  have r : reg O₀ x.val := by
    intro i j
    simpa [dif] using add_mem (hi i j) (rone O₀ (I:=I) i j)
  have rp (a : ℕ) : reg O₀ (x^a).val := by
    induction a with
    | zero => rw [pow_zero];exact rone O₀
    | succ n ih => rw [pow_succ];exact rmul ih r
  have he : x⁻¹ = x ^ (p ^ bound w - 1) := by
    apply inv_eq_of_mul_eq_one_left
    rw [←pow_succ, Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos _), unipow p hx]
  exact ⟨r,show reg O₀ (x⁻¹).val by rw [he];apply rp⟩

theorem scaled {s : Rˣ} {t : B F} (f : B F →+* R)
    (u : U I R) (du : u.val = tor w (s^2))
    {x y : U I (B F)} (hd : 0 < d) (dy : depth w d y)
    (py : ∀ m, lead w m y = t^m • lead w m x)
    (hx : ∀ m, ¬ d ∣ m → lead w m x = 0)
    (a : s.val ∈ O₀) (b : s.val * f (t^d) ∈ O₀)
    (c : ∀ i j, s.val * f (dif x i j) ∈ O₀) :
    reg O₀ (dif (u*ICv.mp f y*u⁻¹)) := by
  intro i j
  rw [twistDeg du,dif_mp,RingHom.mapMatrix_apply,Matrix.map_apply]
  by_cases h : w i - w j < d
  · rw [dy i j h,map_zero,mul_zero];exact zero_mem _
  have aux : ∃ m : ℕ, w i-w j = (m:ℤ) := ⟨(w i-w j).toNat,by omega⟩
  obtain ⟨m,he⟩ := aux
  have hl : dif y i j = t^m * lead w m x i j := by
    have eq : dif y i j = lead w m y i j := by simp only [lead,part,Matrix.of_apply,if_pos he]
    rw [eq,py,Matrix.smul_apply,smul_eq_mul]
  rw [he,zpow_natCast,hl]
  by_cases hm : d ∣ m
  · obtain ⟨l,rfl⟩ := hm
    have hd' : l ≤ d*l := Nat.le_mul_of_pos_left l hd
    have hh : 1 ≤ d*l := by omega
    have hm' : 2*(d*l) = (2*(d*l)-l-1)+l+1 := by omega
    have h' : lead w (d*l) x i j = dif x i j := by simp only [lead,part,Matrix.of_apply,if_pos he]
    rw [h',←pow_mul,Units.val_pow_eq_pow_val,hm',pow_succ,pow_add,
      pow_mul t,map_mul,map_pow]
    convert mul_mem (mul_mem (pow_mem a (2*(d*l)-l-1)) (pow_mem b l)) (c i j) using 1
    rw [mul_pow];ring
  · rw [hx _ hm,Matrix.zero_apply,mul_zero,map_zero,mul_zero];exact zero_mem _
end
section
variable {R : Type} [Field R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [IsTopologicalDivisionRing R] {J : Type}
lemma closedDep (w : I → ℤ) (d : ℕ) :
    IsClosed {x : U I R | depth w d x} := by
  simp only [depth,up,Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((Units.continuous_val.sub continuous_const).matrix_elem i j) continuous_const

lemma continuousPart (w : I → ℤ) (d : ℕ) :
    Continuous (part w d : M I R → M I R) := by
  apply continuous_matrix
  intro i j
  by_cases h : w i - w j = (d:ℤ)
  · simpa [part,h] using (continuous_id (X:=M I R)).matrix_elem i j
  · simpa [part,h] using (continuous_const (X:=M I R) (y:=(0:R)))

def coords (l : J → M I R) (w : I → ℤ) (d : ℕ) (x : U I R) :=
  fun i => pl (l i) (lead w d x)

lemma continuousCoords (l : J → M I R) (w : I → ℤ) (d : ℕ) :
    Continuous (coords l w d) :=
  continuous_pi fun i => (TMA.pc (l i)).comp ((continuousPart w d).comp
    (Units.continuous_val.sub continuous_const))

lemma coordsMul (l : J → M I R) (hd : 0 < d) {x y : U I R} (dx : depth w d x) (dy : depth w d y) :
    coords l w d (x*y) = coords l w d x + coords l w d y := by
  funext i
  simp only [coords,lead_mul dx dy (show d < d+d by omega),map_add,Pi.add_apply]

def dzone (H : Subgroup (U I R)) (w : I → ℤ) (d : ℕ) (u : H) (K : Subgroup H) : Set H :=
  {x | u*x*u⁻¹ ∈ K ∧ depth w d x.val}

theorem compactZone (H : Subgroup (U I R)) (w : I → ℤ) (d : ℕ) (u : H) (K : Subgroup H)
    (hk : IsCompact (K : Set H)) : IsCompact (dzone H w d u K) :=
  (((Homeomorph.mulLeft u).trans (Homeomorph.mulRight u⁻¹)).isCompact_preimage.mpr hk).inter_right
    ((closedDep w d).preimage continuous_subtype_val)

lemma dzSum [Fintype J] (l : J → M I R) (hd : 0 < d)
    {H : Subgroup (U I R)} {u : H} {K : Subgroup H}
    (b : J → J → R) (h : ∀ i, ∃ x ∈ dzone H w d u K, coords l w d x.val = b i) :
    ∃ x ∈ dzone H w d u K, coords l w d x.val = ∑ i, b i := by
  apply Finset.sum_induction b (fun z => ∃ x ∈ dzone H w d u K, coords l w d x.val = z)
  · rintro _ _ ⟨x,⟨hx,dx⟩,rfl⟩ ⟨y,⟨hy,dy⟩,rfl⟩
    refine ⟨x*y,⟨?_,dx.mul dy⟩,coordsMul l hd dx dy⟩
    convert K.mul_mem hx hy using 1
    group
  · refine ⟨1,⟨by simp,depth.one w d⟩,?_⟩
    funext j
    rw [coords,Subgroup.coe_one,lead_one,map_zero];rfl
  · exact fun i _ => h i
end
section
variable {V : Place F → ValuationSubring (B F)} {s : Place F → F}
variable (hs' : damp V s) (hb : fullBd C V s)
variable (v : Place F) (M₀ : Subgroup (U I (E (V v))))
variable (he : ∀ x ∈ H₀, desc σ x.val → ICv.mp (coeV (V v)) x ∈ M₀)
variable (hk : IsCompact (cut M₀ (O (V v)) : Set M₀))

def dl (V : ValuationSubring (B F)) {J : Type} (l : J → M I (B F)) :=
  fun i => (coeV V).mapMatrix (l i)
def uval (hs' : damp V s) (v : Place F) :
    (E (V v))ˣ := Units.mk0 (emb (V v) (s v)) ((emb (V v)).injective.ne ((hs'.1 v).1) |>.trans_eq (map_zero _))

include hw hp hs p he hs' hb hk in
set_option maxHeartbeats 2300000 in
theorem localLift (hd : 0 < d) (hl : d ≤ bound w)
    (u : M₀) (hu : u.val.val = tor w ((uval hs' v)^2))
    (a : (C d hd).J → E (V v)) (ha : ∀ i, a i ∈ closure (Set.range (emb (V v))))
    (hb' : ∀ i, emb (V v) (s v)*a i ∈ O (V v)) :
    ∃ x ∈ dzone M₀ w d u (cut M₀ (O (V v))),
      coords (dl (V v) (C d hd).l) w d x.val = a := by
  classical
  letI := (C d hd).fin
  let D := dzone M₀ w d u (cut M₀ (O (V v)))
  let L := dl (V v) (C d hd).l
  let f := fun x : M₀ => coords L w d x.val
  let R := E (V v)
  let e := emb (V v)
  let g := coeV (V v)
  have cf : Continuous f := (continuousCoords L w d).comp continuous_subtype_val
  have cD : IsClosed (f '' D) := ((compactZone M₀ w d u _ hk).image cf).isClosed
  let atI := fun (i : (C d hd).J) (r : R) j => if i=j then r else 0
  have total : a = ∑ i, atI i (a i) := by
    funext j
    simp [atI,Finset.sum_apply]
  rw [total]
  apply dzSum L hd
  intro i
  change atI i (a i) ∈ f '' D
  have ci : Continuous (atI i) := continuous_pi fun j => by
    by_cases h : i=j
    · simp only [atI,h,if_true];exact continuous_id
    · simpa [atI,h] using (continuous_const (X:=R) (y:=(0:R)))
  let W := {z : R | e (s v)*z ∈ O (V v)}
  have op : IsOpen W := (Valued.isOpen_valuationSubring _).preimage (continuous_const.mul continuous_id)
  refine closure_minimal (s:=W ∩ Set.range e) (t:=atI i ⁻¹' (f '' D)) ?_
    (cD.preimage ci) (op.inter_closure ⟨hb' i,ha i⟩)
  rintro _ ⟨hr,r,rfl⟩
  obtain ⟨x,hx,dx,sx,ex,px,nx,bx⟩ := hb d hd hl i
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (B F) r) hd
  obtain ⟨y,hy,dy,ey⟩ := hg₀.dilate hx dx hd t
  have ny : normed C d y := by
    intro m hm hm' j
    rw [ey,map_smul,nx _ _ hm',smul_zero]
  let z := fun j : (C d hd).J => if i=j then r else 0
  have py (j) : pl ((C d hd).l j) (lead w d y) = algebraMap F (B F) (z j) := by
    rw [ey,ht,map_smul,ex]
    simp [z,apply_ite (algebraMap F (B F))]
  obtain ⟨y',hy',dy',sy',ey',_,ny'⟩ := rationalLift hs p hw hp C hd z
  have eq := normed.unique C hd hy hy' dy dy' ny ny' (fun j => (py j).trans (ey' j).symm)
  have sy : desc σ y.val := eq.symm ▸ sy'
  let yy : M₀ := ⟨ICv.mp g y,he _ hy sy⟩
  refine ⟨yy,⟨?_,dy.mp g⟩,?_⟩
  · letI := CharP.of_ringHom_of_ne_zero e p (Fact.out : p.Prime).ne_zero
    have tu : depth w 1 (u.val*ICv.mp g y*u.val⁻¹) := by
      intro l j h
      rw [twistDeg hu,(dy.mp g).mono hd l j h,mul_zero]
    exact pairInt p tu (scaled g u.val hu hd dy ey px (hs'.1 v).2 (by rw [ht];exact hr)
      fun l j => bx l j v)
  funext j
  change pl (g.mapMatrix ((C d hd).l j)) (lead w d (ICv.mp g y)) = atI i (e r) j
  rw [lead_mp,pl_eq,←proj_mp,←pl_eq,py]
  unfold atI z
  split
  · rfl
  · rw [map_zero,map_zero]
end
section
variable {V : Place F → ValuationSubring (B F)}
variable {M₀ : ∀ v, Subgroup (U I (E (V v)))}
def localOK (σ : G F →* Equiv.Perm I) (S : Set (MvPolynomial (ICv.Z I) ℤ))
    (V : Place F → ValuationSubring (B F))
    (H : ∀ v, Subgroup (U I (E (V v)))) :=
  ∀ v, ∀ x, x ∈ H v ↔ ICv.good S x ∧ x.val ∈ closure (source (fun _ => 1) σ (coeV (V v)))

variable (hl : localOK σ S V M₀)
include hl hs in
lemma inH (v) (x : U I (B F)) (hx : x ∈ H₀) (h : desc σ x.val) :
    ICv.mp (coeV (V v)) x ∈ M₀ v :=
  (hl v _).mpr ⟨ICv.go _ ((hs x).mp hx),subset_closure ⟨_,(fix_eq _).mpr h,rfl⟩⟩

lemma locD (w : I → ℤ) (d : ℕ) {x l : M I (B F)}
    (h : desc σ l) (hx : desc σ x) (hw : ∀ g i, w (σ g i) = w i) :
    ∃ a : F, algebraMap F (B F) a = pl l (part w d (x-1)) := by
  have e : desc σ (part w d (x-1)) := by
    refine ⟨spart ?_ _ _,fun g => ?_⟩
    · rw [sreg]
      exact fun i j => sub_mem ((sreg _).mp hx.1 _ _) ((sreg _).mp sone _ _)
    · exact (equivM.sub (show equivM σ g x x from hx.2 g) (equivM.one _ _)).part (hw g) _
  exact rational (mem_separableClosure_iff.mp (spl h.1 e.1))
    fun g => ((show equivM σ g _ _ from e.2 g).pl h).symm

lemma partMap {R : Type} [Field R] (f : k →+* R) (w : I → ℤ) (m : ℕ) (x : M I k) :
    f.mapMatrix (part w m x) = part w m (f.mapMatrix x) := by
  ext i j
  simp [part,RingHom.mapMatrix_apply,apply_ite f]

variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]
variable (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
include hv K hw hl in
lemma coordsBase (d : ℕ) (x : A V M₀) {l : M I (B F)} (h : desc σ l) :
    base V (fun v => pl ((coeV (V v)).mapMatrix l) (lead w d (x v).val)) := by
  constructor
  · intro v
    let f := coeV (V v)
    let q := fun m : M I (E (V v)) => pl (f.mapMatrix l) (part w d (m-1))
    have cq : Continuous q := (TMA.pc _).comp ((continuousPart w d).comp
      (continuous_id.sub continuous_const))
    have e : (x v).val.val ∈ closure (source (fun _ => 1) σ f) :=
      ((hl v _).mp (x v).property).2
    apply closure_minimal (t:=q ⁻¹' closure (Set.range (emb (V v)))) _ (isClosed_closure.preimage cq) e
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨r,hr⟩ := locD w d h ((fix_eq _).mp hb) hw
    apply subset_closure
    refine ⟨r,?_⟩
    change f (algebraMap F (B F) r) = _
    rw [hr,pl_eq,proj_mp,partMap,map_sub,map_one]
    rfl
  filter_upwards [eReg K V hv l,x.property] with v h₁ h₂
  have hi : intPair (O (V v)) (x v).val := h₂
  apply rproj h₁
  intro i j
  simp only [lead,part,Matrix.of_apply]
  split
  · exact rsub hi.1 (rone _) i j
  · exact zero_mem _
end
section
variable (V : Place F → ValuationSubring (B F)) (M₀ : ∀ v, Subgroup (U I (E (V v))))
abbrev Kloc (v) := cut (M₀ v) (O (V v))
def valAt (v : Place F) : A V M₀ →* U I (E (V v)) where
  toFun x := (x v).val
  map_one' := rfl
  map_mul' _ _ := rfl

def filt (w : I → ℤ) (d : ℕ) : Subgroup (A V M₀) :=
 ⟨⟨⟨{x | ∀ v, depth w (d+1) (valAt V M₀ v x)}, by
       intro x y hx hy v
       rw [map_mul];exact (hx v).mul (hy v)⟩,
      fun _ => depth.one w _⟩,by
    intro x hx v
    rw [map_inv];exact (hx v).inv (by omega)⟩

theorem filtClosed (w : I → ℤ) (d : ℕ) : IsClosed (filt V M₀ w d : Set (A V M₀)) := by
  change IsClosed {x : A V M₀ | ∀ v, depth w (d+1) (valAt V M₀ v x)}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun v => (closedDep w _).preimage (show Continuous (valAt V M₀ v)
    from continuous_subtype_val.comp (RestrictedProduct.continuous_eval _))

def ratSG (σ : G F →* Equiv.Perm I) : Subgroup (A V M₀) := by
  let U : Set (A V M₀) := {x | ∃ m, fixM (fun _ => 1) σ m ∧
    ∀ v, (x v).val.val = (coeV (V v)).mapMatrix m}
  refine ⟨⟨⟨U,?_⟩,?_⟩,?_⟩
  · rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a*b,fmul _ _ ha hb,fun v => by
      change (x v).val.val * (y v).val.val = _
      rw [ea,eb,map_mul]⟩
  · exact ⟨1,fone _ _,fun _ => (map_one _).symm⟩
  · rintro x ⟨a,ha,ea⟩
    have h (v) : ((coeV (V v)).mapMatrix a).det ≠ 0 := by
      rw [←ea]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (x v).val.isUnit).ne_zero
    rcases isEmpty_or_nonempty (Place F) with h'|⟨v⟩
    · exact ⟨1,fone _ _,fun v => isEmptyElim v⟩
    refine ⟨a⁻¹,finv _ _ ha (minv _ _ (h (Classical.choice v))).1,fun t => ?_⟩
    rw [← (minv _ _ (h t)).2,←ea]
    exact (Matrix.inv_eq_right_inv (x t).val.val_inv).symm

def boxSG : Subgroup (A V M₀) :=
  ⟨⟨⟨{x | ∀ v, x v ∈ Kloc V M₀ v},fun {_ _} a b v => (Kloc V M₀ v).mul_mem (a v) (b v)⟩,
    fun v => (Kloc V M₀ v).one_mem⟩,fun {_} a v => (Kloc V M₀ v).inv_mem (a v)⟩

theorem boxCp (hk : ∀ v, IsCompact (Kloc V M₀ v : Set (M₀ v))) :
    IsCompact (boxSG V M₀ : Set (A V M₀)) := by
  letI : ∀ v, CompactSpace ↥(Kloc V M₀ v : Set (M₀ v)) :=
    fun v => isCompact_iff_compactSpace.mp (hk v)
  let f := RestrictedProduct.structureMap (fun v => ↥(M₀ v))
     (fun v => (Kloc V M₀ v : Set (M₀ v))) cofinite
  have e : (boxSG V M₀ : Set (A V M₀)) = Set.range f :=
    (RestrictedProduct.range_structureMap (fun v => ↥(M₀ v)) (fun v => (Kloc V M₀ v : Set (M₀ v)))).symm
  rw [e]
  exact isCompact_range (show Continuous f from RestrictedProduct.isEmbedding_structureMap.continuous)

theorem boxOp (hk : ∀ v, IsOpen (Kloc V M₀ v : Set (M₀ v))) :
    IsOpen (boxSG V M₀ : Set (A V M₀)) := RestrictedProduct.isOpen_forall_mem hk

def wrap (w : I → ℤ) (u : A V M₀) : Subgroup (A V M₀) :=
  (boxSG V M₀).comap (MulAut.conj u).toMonoidHom ⊓ filt V M₀ w 0

theorem wrapCp [IsTopologicalGroup (A V M₀)] (w : I → ℤ) (u : A V M₀) (hk : ∀ v, IsCompact (Kloc V M₀ v : Set (M₀ v))) :
    IsCompact (wrap V M₀ w u : Set (A V M₀)) :=
  (((Homeomorph.mulLeft u).trans (Homeomorph.mulRight u⁻¹)).isCompact_preimage.mpr
    (boxCp V M₀ hk)).inter_right (filtClosed _ _ w _)
end
section
variable {V : Place F → ValuationSubring (B F)} {M₀ : ∀ v, Subgroup (U I (E (V v)))}
variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]
variable (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
variable (hl : localOK σ S V M₀)
variable (ht : ∀ t : (B F)ˣ, ∃ y∈H₀, y.val = tor w t)
variable {s : Place F → F} (hs' : damp V s)

include hl hv K hs in
theorem globalPoint {x : U I (B F)} (hx : x ∈ H₀) (h : desc σ x.val) :
    ∃ y ∈ ratSG V M₀ σ, ∀ v, valAt V M₀ v y = ICv.mp (coeV (V v)) x := by
  let z : ∀ v, M₀ v := fun v => ⟨_,inH hs hl v x hx h⟩
  have hz : ∀ᶠ v in cofinite, z v ∈ Kloc V M₀ v := by
    filter_upwards [eReg K V hv x.val,eReg K V hv x.inv] with v a b
    exact ⟨a,b⟩
  exact ⟨⟨z,hz⟩,⟨x.val,(fix_eq _).mpr h,fun v => rfl⟩,fun v => rfl⟩

theorem torMap {R : Type} [Field R] (f : k →+* R) (w : I → ℤ) (t : kˣ) :
    f.mapMatrix (tor w t) = tor w (Units.map f.toMonoidHom t) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [tor,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.diagonal_apply_eq,
      ←map_zpow,Units.coe_map]
    rfl
  · simp [tor,RingHom.mapMatrix_apply,Matrix.diagonal_apply_ne _ h]

include hw in
theorem descTor (u : Fˣ) :
    desc σ (tor w (Units.map (algebraMap F (B F)).toMonoidHom u)) := by
  rw [←torMap]
  constructor
  · rw [sreg]
    exact fun i j => (scF F).algebraMap_mem _
  intro g i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,AlgEquiv.commutes,tor,Matrix.diagonal_apply,
    EmbeddingLike.apply_eq_iff_eq,hw]

include hl hw ht hs hs' in
theorem uniformizer :
    ∃ u : A V M₀, (∀ v, (u v).val.val = tor w ((uval hs' v)^2)) ∧
      ∀ᶠ v in cofinite, u v = 1 := by
  let f := algebraMap F (B F)
  let s' := fun v => Units.mk0 (s v) (hs'.1 v).1
  choose y hy ey using fun v => ht (Units.map f.toMonoidHom (s' v ^ 2))
  have hd (v) : desc σ (y v).val := by rw [ey];exact descTor hw _
  let u : ∀ v, M₀ v := fun v => ⟨_,inH hs hl v _ (hy v) (hd v)⟩
  have e (v) : (u v).val.val = tor w (uval hs' v ^ 2) := by
    let a := coeV (V v)
    change a.mapMatrix (y v).val = _
    rw [ey,torMap,map_pow,map_pow,show Units.map a.toMonoidHom (Units.map f.toMonoidHom (s' v)) = uval hs' v by apply Units.ext; rfl]
  have eu : ∀ᶠ v in cofinite, u v = 1 := by
    filter_upwards [hs'.2] with v ev
    apply Subtype.ext
    apply Units.ext
    have uv : uval hs' v = 1 := Units.ext (show emb (V v) (s v) = 1 by rw [ev,map_one])
    rw [e,uv]
    simp [tor,Matrix.diagonal_one]
  exact ⟨⟨u,eu.mono (fun v h => h.symm ▸ (Kloc V M₀ v).one_mem)⟩,e,eu⟩
variable (hb : fullBd C V s) (ha : adjusts V s) (hk : ∀ v, IsCompact (Kloc V M₀ v : Set (M₀ v)))

include K hv hl hs p hw hp hs' hb ha hk in
set_option maxHeartbeats 2000000 in
lemma nextStep (u : A V M₀) (hu : ∀ v, (u v).val.val = tor w (uval hs' v ^ 2))
    (eu : ∀ᶠ v in cofinite, u v = 1)
    (d : ℕ) (le : d < bound w) (x : A V M₀) (hx : x ∈ filt V M₀ w d) :
    ∃ r ∈ ratSG V M₀ σ, r ∈ filt V M₀ w d ∧ ∃ z ∈ wrap V M₀ w u, z ∈ filt V M₀ w d ∧
      r⁻¹*x*z⁻¹ ∈ filt V M₀ w (d+1) := by
  classical
  let D := C (d+1) (Nat.succ_pos d)
  let l := fun v => dl (V v) D.l
  let y := fun i v => pl (l v i) (lead w (d+1) (x v).val)
  have yi (i) : base V (y i) := coordsBase hw hl K hv (d+1) x (D.hl i)
  choose a ea using fun i => ha (y i) (yi i)
  let b := fun v i => y i v - emb (V v) (a i)
  have eb (v i) : b v i ∈ closure (Set.range (emb (V v))) := by
    let f := fun z => z - emb (V v) (a i)
    have h : Continuous f := continuous_id.sub continuous_const
    refine closure_minimal (s:=Set.range (emb (V v))) (t:=f ⁻¹' closure (Set.range (emb (V v))))
      ?_ (isClosed_closure.preimage h) ((yi i).1 v)
    rintro _ ⟨r,rfl⟩
    exact subset_closure ⟨r-a i,map_sub _ _ _⟩
  obtain ⟨g,hg,dg,sg,eg,_⟩ := rationalLift hs p hw hp C (Nat.succ_pos d) a
  obtain ⟨r,hr,er⟩ := globalPoint hs K hv hl hg sg
  have dr (v) : depth w (d+1) (valAt V M₀ v r) := by rw [er];exact dg.mp _
  choose z hz ez using fun v => localLift hs p hw hp C hs' hb v _ (inH hs hl v) (hk v)
    (Nat.succ_pos d) le (u v) (hu v) (b v) (eb v) (fun i => ea i v)
  have ze : ∀ᶠ v in cofinite, z v ∈ Kloc V M₀ v := by
    filter_upwards [eu] with v hv
    simpa only [hv,one_mul,inv_one,mul_one] using (hz v).1
  let Z : A V M₀ := ⟨z,ze⟩
  have dz (v) : depth w (d+1) (valAt V M₀ v Z) := (hz v).2
  have dx (v) : depth w (d+1) (valAt V M₀ v x) := hx v
  have Zm : Z ∈ wrap V M₀ w u :=
    ⟨fun v => (hz v).1,fun v => (dz v).mono (by omega)⟩
  refine ⟨r,hr,dr,Z,Zm,dz,?_⟩
  intro v
  have good : ICv.good S (valAt V M₀ v (r⁻¹*x*Z⁻¹)) :=
    ((hl v _).mp ((r⁻¹*x*Z⁻¹) v).property).1
  apply extendInj hs (coeV (V v)) (Nat.succ_pos d) D _ good
  · rw [map_mul,map_mul,map_inv,map_inv]
    exact (((dr v).inv (by omega)).mul (dx v)).mul ((dz v).inv (by omega))
  intro i
  let f := pl (l v i)
  have rr : f (lead w (d+1) (valAt V M₀ v r)) = emb (V v) (a i) := by
    change pl ((coeV (V v)).mapMatrix (D.l i)) _ = _
    rw [er,lead_mp,pl_eq,←proj_mp,←pl_eq]
    exact congrArg (coeV (V v)) (eg i)
  have zz : f (lead w (d+1) (valAt V M₀ v Z)) =
      f (lead w (d+1) (valAt V M₀ v x)) - emb (V v) (a i) := congrFun (ez v) i
  change f _ = _
  have pos := Nat.succ_pos d
  rw [map_mul,map_mul,map_inv,map_inv,lead_mul (((dr v).inv pos).mul (dx v)) ((dz v).inv pos)
    (by omega),lead_mul ((dr v).inv pos) (dx v) (by omega),lead_inv (dr v) pos,lead_inv (dz v) pos,
    map_add,map_add,map_neg,map_neg,rr,zz]
  abel
theorem filtr {d e : ℕ} (h : d ≤ e) : filt V M₀ w e ≤ filt V M₀ w d :=
  fun _ hx v => (hx v).mono (by omega)

theorem atEnd {d : ℕ} (h : bound w ≤ d) (x : A V M₀) (hx : x ∈ filt V M₀ w d) : x=1 :=
  RestrictedProduct.ext _ _ fun v => Subtype.ext ((hx v).finish (by omega))

theorem commLayer (d : ℕ) (x y : A V M₀)
    (hx : x ∈ filt V M₀ w d) (hy : y ∈ filt V M₀ w 0) :
    (x*y)*(y*x)⁻¹ ∈ filt V M₀ w (d+1) := by
  intro v
  rw [map_mul,map_inv,map_mul,map_mul]
  have a := hx v
  have b := hy v
  have c : depth w 1 (valAt V M₀ v x) := a.mono (by omega)
  exact ((c.mul b).adjust (b.mul c) (fun i _ hi => by
    rw [lead_mul a b (by omega),lead_mul b a (by omega),add_comm]) (by omega)).1

include hs hw hp p K hv hl ht hk in
set_option maxHeartbeats 2400000 in
theorem factorAll [IsTopologicalGroup (A V M₀)] (ho : IsOpen (σ.ker : Set (G F))) :
    ∃ L : Subgroup (A V M₀), IsCompact (L : Set (A V M₀)) ∧ L ≤ filt V M₀ w 0 ∧
      ∀ d y, y ∈ filt V M₀ w d → ∃ r ∈ ratSG V M₀ σ, r ∈ filt V M₀ w d ∧
        ∃ z ∈ L, z ∈ filt V M₀ w d ∧ y = r*z := by
  classical
  let hg := graded ht
  let c := fun m hm => Classical.choice (charts p ho (hg.layer m hm))
  obtain ⟨s,hs',ha,hb⟩ := common hs p hw hp c V hv K
  obtain ⟨u,hu,eu⟩ := uniformizer hs hw hl ht hs'
  let D := filt V M₀ w
  let R := ratSG V M₀ σ
  let L := wrap V M₀ w u
  refine ⟨L,wrapCp _ _ _ _ hk,inf_le_right,fun d => ?_⟩
  suffices ∀ m : ℕ, bound w ≤ d+m → ∀ y ∈ D d, ∃ r ∈ R, r ∈ D d ∧
        ∃ z ∈ L, z ∈ D d ∧ y = r*z from this (bound w) (by omega)
  intro m
  induction m generalizing d with
  | zero =>
    intro h y hy
    exact ⟨1,R.one_mem,(D d).one_mem,1,L.one_mem,(D d).one_mem,by
      rw [atEnd (by simpa using h) y hy,one_mul]⟩
  | succ m ih =>
    intro h y hy
    by_cases hd : bound w ≤ d
    · exact ih d (by omega) y hy
    obtain ⟨r,hr,dr,z,hz,dz,h1⟩ :=
      nextStep hs p hw hp c K hv hl hs' hb ha hk u hu eu d (by omega) y hy
    obtain ⟨a,ra,da,b,lb,db,e⟩ := ih (d+1) (by omega) _ h1
    have le : D (d+1) ≤ D d := filtr (Nat.le_succ d)
    refine ⟨r*a,R.mul_mem hr ra,(D d).mul_mem dr (le da),b*z,L.mul_mem lb hz,
      (D d).mul_mem (le db) dz,?_⟩
    calc
      _ = r*(r⁻¹*y*z⁻¹)*z := by group
      _ = _ := by rw [e];group
end
section
open scoped Pointwise
lemma finGen {U R : Type} [Group U] [Ring R] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) R] (f : U →* R) (hf : Function.Injective f) (s : Set U)
    (hs : s.Finite) (m : ℕ)
    (nil : ∀ l : List ↥(s ∪ s⁻¹), m < l.length → (l.map (fun x => f x.val - 1)).prod = 0) :
    (Subgroup.closure s : Set U).Finite := by
  classical
  let T := ↥(s ∪ s⁻¹)
  letI : Finite T := Set.finite_coe_iff.mpr (hs.union hs.inv)
  let v := fun x : T => f x.val - 1
  let g := fun l : List T => (l.map v).prod
  have h : (Set.range g).Finite := by
    refine (((List.finite_length_le T m).image g).insert 0).subset ?_
    rintro _ ⟨l,rfl⟩
    rcases le_or_gt l.length m with e|e
    · exact Or.inr ⟨l,e,rfl⟩
    exact Or.inl (nil l e)
  let P := Submodule.span (ZMod p) (Set.range g)
  letI : Module.Finite (ZMod p) P := Module.Finite.span_of_finite _ h
  have fP : (P : Set R).Finite := Set.finite_coe_iff.mp (Module.finite_of_finite (ZMod p))
  have step (a : T) {x : R} (hx : x ∈ P) : v a*x ∈ P := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨l,rfl⟩ := h
      exact Submodule.subset_span ⟨a::l,by simp [g]⟩
    | zero => rw [mul_zero];exact P.zero_mem
    | add x y _ _ hx hy => rw [mul_add];exact P.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm];exact P.smul_mem a hx
  let L : Submonoid U := ⟨⟨{a | ∀ x ∈ P, f a * x ∈ P},by
    intro a b ha hb x hx
    rw [map_mul,mul_assoc]
    exact ha _ (hb x hx)⟩,by intro x hx; rwa [map_one,one_mul]⟩
  have le : (Subgroup.closure s).toSubmonoid ≤ L := by
    rw [Subgroup.closure_toSubmonoid,Submonoid.closure_le]
    intro a h x hx
    have r := step ⟨a,h⟩ hx
    change (f a - 1)*x ∈ P at r
    rw [sub_mul,one_mul] at r
    simpa using P.add_mem r hx
  refine Set.Finite.of_injOn (f:=f) ?_ hf.injOn fP
  intro a ha
  have o : (1:R) ∈ P := Submodule.subset_span ⟨[],rfl⟩
  change f a ∈ P
  simpa only [mul_one] using le ha 1 o

variable (V : Place F → ValuationSubring (B F)) (M₀ : ∀ v, Subgroup (U I (E (V v))))
abbrev Md := ∀ v, M I (E (V v))
def rep : A V M₀ →* Md (I:=I) V where
  toFun x v := (x v).val.val
  map_one' := rfl
  map_mul' _ _ := rfl

include p in
lemma finiteHere (w : I → ℤ) (s : Set (A V M₀)) (hs : s.Finite)
    (h : s ⊆ filt V M₀ w 0) : (Subgroup.closure s : Set (A V M₀)).Finite := by
  letI : ∀ v, CharP (E (V v)) p := fun v =>
    CharP.of_ringHom_of_ne_zero (emb (V v)) p (Fact.out : p.Prime).ne_zero
  letI : ∀ v, Algebra (ZMod p) (E (V v)) := fun v => ZMod.algebra _ _
  let f := rep V M₀
  have hi : Function.Injective f := fun _ _ e =>
    RestrictedProduct.ext _ _ fun v => Subtype.ext (Units.ext (congrFun e v))
  apply finGen p f hi s hs (bound w)
  intro l hl
  funext v
  apply up.finish (w:=w) (d:=l.length) _ hl
  clear hl
  induction l with
  | nil =>
    change up w 0 (1 : M I (E (V v)))
    intro i j h
    simp [Matrix.one_apply,show i ≠ j by intro e;subst i;omega]
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,Pi.mul_apply]
    have hx : x.val ∈ filt V M₀ w 0 := by
      rcases x.property with h' | h'
      · exact h h'
      exact (filt V M₀ w 0).inv_mem_iff.mp (h h')
    rw [Nat.add_comm]
    exact up.mul (hx v) ih
end
section
variable {Y : Type} [Group Y]
structure Tower (Y : Type) [Group Y] where
  D : ℕ → Subgroup Y
  m : ℕ
  R : Subgroup Y
  L : Subgroup Y
  le : L ≤ D 0
  down : Antitone D
  last : ∀ d, m ≤ d → ∀ y ∈ D d, y = 1
  commute : ∀ d x y, x ∈ D d → y ∈ D 0 → x*y*(y*x)⁻¹ ∈ D (d+1)
  factor : ∀ d y, y ∈ D d → ∃ r ∈ R, r ∈ D d ∧ ∃ z ∈ L, z ∈ D d ∧ y = r*z

namespace Tower
variable (T : Tower Y) (J : Subgroup Y) (W : Finset Y)
structure Sample where
  H : Subgroup Y
  le : H ≤ T.L
  fin : (H : Set Y).Finite
  cover : ∀ d, ∀ c ∈ T.L, c ∈ T.D d → ∃ r ∈ H, r ∈ T.D d ∧
    ∀ t ∈ T.L, ∀ x ∈ W, (r*t*x)⁻¹*(c*t*x) ∈ J

theorem samples [TopologicalSpace Y] [IsTopologicalGroup Y]
    (hc : IsCompact (T.L : Set Y)) (hd : ∀ d, IsClosed (T.D d : Set Y))
    (hf : ∀ s : Set Y, s.Finite → s ⊆ T.D 0 → (Subgroup.closure s : Set Y).Finite)
    (hj : IsOpen (J : Set Y)) : Nonempty (Sample T J W) := by
  classical
  let K := (fun u : Y × Y => u.1*u.2) '' ((T.L : Set Y) ×ˢ (W : Set Y))
  have hk : IsCompact K := (hc.prod W.finite_toSet.isCompact).image continuous_mul
  let f := fun a : Y × Y => a.2⁻¹*a.1*a.2
  have of' : IsOpen (f ⁻¹' (J : Set Y)) :=
    hj.preimage ((continuous_snd.inv.mul continuous_fst).mul continuous_snd)
  have sub : ({1} : Set Y) ×ˢ K ⊆ f ⁻¹' (J : Set Y) := by
    rintro ⟨u,t⟩ ⟨rfl : u=1,_⟩
    change t⁻¹*1*t ∈ J
    simpa using J.one_mem
  obtain ⟨U,V,ou,_,u1,hv,su⟩ := generalized_tube_lemma isCompact_singleton hk of' sub
  let b := fun d => (T.L : Set Y) ∩ T.D d
  have cover (d : ℕ) : ∃ s ⊆ b d, s.Finite ∧ ∀ c ∈ b d, ∃ r ∈ s, r⁻¹*c ∈ U := by
    let a := fun r : Y => {c : Y | r⁻¹*c ∈ U}
    have ho (r : Y) : IsOpen (a r) := ou.preimage (continuous_const.mul continuous_id)
    have he : b d ⊆ ⋃ r ∈ b d, a r := by
      intro y hy
      refine Set.mem_iUnion₂.mpr ⟨y,hy,?_⟩
      change y⁻¹*y ∈ U
      rw [inv_mul_cancel];exact u1 rfl
    obtain ⟨s,e,i,z⟩ := (hc.inter_right (hd d)).elim_finite_subcover_image (fun r _ => ho r) he
    exact ⟨s,e,i,fun c h => by obtain ⟨i,hi,y⟩ := Set.mem_iUnion₂.mp (z h);exact ⟨i,hi,y⟩⟩
  choose a ha hfin app using cover
  let s := ⋃ i : Fin (T.m+1), a i.val
  have sle : Subgroup.closure s ≤ T.L := by
    rw [Subgroup.closure_le]
    exact Set.iUnion_subset fun i _ h => (ha _ h).1
  refine ⟨⟨_,sle,hf _ (Set.finite_iUnion (fun i => hfin i.val))
    (fun _ h => T.le (sle (Subgroup.subset_closure h))),?_⟩⟩
  intro d c hc dc
  by_cases he : T.m ≤ d
  · refine ⟨1,(Subgroup.closure s).one_mem,(T.D d).one_mem,fun t ht x hx => ?_⟩
    rw [T.last d he c dc,inv_mul_cancel]
    exact J.one_mem
  obtain ⟨r,hr,er⟩ := app d c ⟨hc,dc⟩
  have rs : r ∈ s := Set.mem_iUnion.mpr ⟨⟨d,by omega⟩,hr⟩
  refine ⟨r,Subgroup.subset_closure rs,(ha d hr).2,fun t ht x hx => ?_⟩
  have tt : t*x ∈ K := ⟨(t,x),⟨ht,hx⟩,rfl⟩
  have a1 : (t*x)⁻¹*(r⁻¹*c)*(t*x) ∈ J := su (a:=(r⁻¹*c,t*x)) ⟨er,hv tt⟩
  rwa [show (r*t*x)⁻¹*(c*t*x) = (t*x)⁻¹*(r⁻¹*c)*(t*x) by group]
namespace Sample
variable {T J W} (P : Sample T J W)
def bag (d : ℕ) : Finset Y :=
  (P.fin.inter_of_left (T.D d : Set Y)).toFinset

theorem mb {d} {x : Y} : x ∈ P.bag d ↔ x ∈ P.H ∧ x ∈ T.D d :=
  Set.Finite.mem_toFinset _

theorem non (d) : (P.bag d).Nonempty := ⟨1,P.mb.mpr ⟨P.H.one_mem,(T.D d).one_mem⟩⟩
theorem right {d} {x y} (h : x ∈ P.bag d) (g : y ∈ P.bag d) : x*y ∈ P.bag d :=
  P.mb.mpr ⟨P.H.mul_mem (P.mb.mp h).1 (P.mb.mp g).1,
    (T.D d).mul_mem (P.mb.mp h).2 (P.mb.mp g).2⟩

theorem inverse {d} {x} (h : x ∈ P.bag d) : x⁻¹ ∈ P.bag d :=
  P.mb.mpr ⟨P.H.inv_mem (P.mb.mp h).1,(T.D d).inv_mem (P.mb.mp h).2⟩

theorem sumRight {A : Type} [AddCommMonoid A] (f : Y → A) {d : ℕ} {r : Y} (hr : r ∈ P.bag d) :
    ∑ a ∈ P.bag d, f (a*r) = ∑ a ∈ P.bag d, f a :=
  Finset.sum_nbij' (· * r) (· * r⁻¹) (fun _ h => P.right h hr)
    (fun _ h => P.right h (P.inverse hr)) (fun _ _ => mul_inv_cancel_right _ _)
    (fun _ _ => inv_mul_cancel_right _ _) (fun _ _ => rfl)

theorem sumLeft {A : Type} [AddCommMonoid A] (f : Y → A) {d : ℕ} {r : Y} (hr : r ∈ P.bag d) :
    ∑ a ∈ P.bag d, f (r*a) = ∑ a ∈ P.bag d, f a :=
  Finset.sum_nbij' (r * ·) (r⁻¹ * ·) (fun _ h => P.right hr h)
    (fun _ h => P.right (P.inverse hr) h) (fun _ _ => inv_mul_cancel_left _ _)
    (fun _ _ => mul_inv_cancel_left _ _) (fun _ _ => rfl)

def total (f : Y → ℕ) (d : ℕ) (t : Y) := ∑ a ∈ P.bag d, f (a*t)

theorem stack (f : Y → ℕ) (d : ℕ) (t : Y) :
    (P.bag (d+1)).card * P.total f d t = ∑ a ∈ P.bag d, P.total f (d+1) (a*t) := by
  symm
  simp only [total]
  rw [Finset.sum_comm]
  have e (x) (hx : x ∈ P.bag (d+1)) :
      ∑ a ∈ P.bag d, f (x*(a*t)) = ∑ a ∈ P.bag d, f (a*t) := by
    simp_rw [←mul_assoc]
    have b := P.mb.mp hx
    exact P.sumLeft (fun a => f (a*t)) (P.mb.mpr ⟨b.1,T.down (Nat.le_succ d) b.2⟩)
  rw [Finset.sum_congr rfl e,Finset.sum_const,smul_eq_mul]
variable {x : Y} (hx : x ∈ W) (f : Y → ℕ)
    (hr : ∀ r ∈ T.R ⊓ T.D 0, ∀ y, f (r*y) = f y)
    (hj : ∀ a b, (a*x)⁻¹*(b*x) ∈ J → f b = f a)

def stable (d : ℕ) :=
  (∀ r ∈ T.R ⊓ T.D 0, ∀ t ∈ T.D 0, P.total f d (r*t) = P.total f d t) ∧
    ∀ y ∈ T.D d, ∀ t ∈ T.D 0, P.total f d (y*t) = P.total f d t

include hx hj in
theorem move (d : ℕ) (c : Y) (hc : c ∈ T.L) (dc : c ∈ T.D d) (t : Y) (ht : t ∈ T.L) :
    P.total f d (c*t) = P.total f d t := by
  obtain ⟨r,hr,dr,e⟩ := P.cover d c hc dc
  refine Eq.trans ?_ (P.sumRight (fun a => f (a*t)) (P.mb.mpr ⟨hr,dr⟩))
  refine Finset.sum_congr rfl fun a _ => hj _ _ ?_
  rw [←mul_assoc a c, show (a*r*t*x)⁻¹*(a*c*t*x) = (r*t*x)⁻¹*(c*t*x) by group]
  exact e t ht x hx

theorem conjug {d : ℕ} {y r} (hy : y ∈ T.D d) (hr : r ∈ T.D 0) :
    r⁻¹*y*r ∈ T.D d := by
  have e := T.down (Nat.le_succ d) (T.commute d y r⁻¹ hy ((T.D 0).inv_mem hr))
  rw [show r⁻¹*y*r = (y*r⁻¹*(r⁻¹*y)⁻¹)⁻¹*y by group]
  exact (T.D d).mul_mem ((T.D d).inv_mem e) hy

include hx hj in
theorem descend (d : ℕ) (ih : P.stable f (d+1)) : P.stable f d := by
  have rr (r) (hr : r ∈ T.R ⊓ T.D 0) (t) (ht : t ∈ T.D 0) :
      P.total f d (r*t) = P.total f d t := by
    apply Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr (P.non (d+1)))
    rw [P.stack,P.stack]
    refine Finset.sum_congr rfl fun a ha => ?_
    have da := (P.mb.mp ha).2
    have u := (T.D 0).mul_mem (T.down (Nat.zero_le d) da) ht
    have c := T.commute d a r da hr.2
    rw [show a*(r*t) = (a*r*(r*a)⁻¹)*(r*(a*t)) by group,
      ih.2 _ c _ ((T.D 0).mul_mem hr.2 u),ih.1 r hr _ u]
  refine ⟨rr,fun y hy t ht => ?_⟩
  obtain ⟨r,hr,dr,z,hz,_,rfl⟩ := T.factor 0 t ht
  have dy := conjug hy dr
  obtain ⟨a,ha,da,c,hc,dc,e⟩ := T.factor d _ dy
  have ll := T.le (T.L.mul_mem hc hz)
  have d0 := T.down (Nat.zero_le d) da
  rw [show y*(r*z) = r*((r⁻¹*y*r)*z) by group,e,mul_assoc a c z,rr _ ⟨hr,dr⟩ _
    ((T.D 0).mul_mem d0 ll),rr _ ⟨ha,d0⟩ _ ll,rr _ ⟨hr,dr⟩ _ (T.le hz)]
  exact P.move hx f hj d c hc dc z hz

include hx hj hr in
theorem invariant (y : Y) (hy : y ∈ T.D 0) :
    ∑ a ∈ P.bag 0, f (a*y) = ∑ a ∈ P.bag 0, f a := by
  have e (d : ℕ) (hd : T.m ≤ d) : P.stable f d := by
    have u : P.bag d = {1} := by
      ext a
      rw [P.mb,Finset.mem_singleton]
      exact ⟨fun h => T.last d hd _ h.2,by rintro rfl; exact ⟨P.H.one_mem,(T.D d).one_mem⟩⟩
    constructor
    · intro r h t _
      simp only [total,u,Finset.sum_singleton,one_mul,hr r h]
    intro y h t _
    rw [T.last d hd y h,one_mul]
  have g (m d : ℕ) (hd : T.m ≤ d + m) : P.stable f d := by
    induction m generalizing d with
    | zero => exact e d (by omega)
    | succ m ih => exact P.descend hx f hj d (ih (d+1) (by omega))
  simpa only [total,mul_one] using (g T.m 0 (by omega)).2 y hy 1 (T.D 0).one_mem
theorem matcheq {α β : Type} [Fintype α] (a b : α → β)
    (h : ∀ g : β → ℕ, ∑ i, g (a i) = ∑ i, g (b i)) :
    ∃ e : Equiv.Perm α, ∀ i, a i = b (e i) := by
  classical
  have c (j : β) : Fintype.card {i // a i = j} = Fintype.card {i // b i = j} := by
    have r := h (fun z => if z = j then 1 else 0)
    simpa only [Fintype.card_subtype,Finset.sum_boole,Nat.cast_id] using r
  let e := fun j => Fintype.equivOfCardEq (c j)
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv b)),fun i => ?_⟩
  exact (e (a i) ⟨i,rfl⟩).property.symm

include hx in
theorem permute (y : Y) (hy : y ∈ T.D 0) :
    ∃ e : Equiv.Perm ↥(P.bag 0), ∀ a : ↥(P.bag 0), ∃ r ∈ T.R, r ∈ T.D 0 ∧
      ∃ u ∈ J, a.val*y*x = r*(e a).val*x*u := by
  let H := T.R ⊓ T.D 0
  let g := fun t => DoubleCoset.mk H J (t*x)
  have r (δ) (h : δ ∈ H) (t) : g (δ*t) = g t :=
    DoubleCoset.eq.mpr ⟨δ⁻¹,H.inv_mem h,1,J.one_mem,by group⟩
  have j (a b) (h : (a*x)⁻¹*(b*x) ∈ J) : g b = g a :=
    (DoubleCoset.eq.mpr ⟨1,H.one_mem,_,h,by group⟩).symm
  have cnt (u : DoubleCoset.Quotient (H : Set Y) J → ℕ) :
      ∑ a : ↥(P.bag 0), u (g (a.val*y)) = ∑ a : ↥(P.bag 0), u (g a.val) := by
    rw [Finset.sum_coe_sort _ (fun a => u (g (a*y))), Finset.sum_coe_sort _ (fun a => u (g a))]
    exact P.invariant hx (fun a => u (g a)) (fun δ h t => congrArg u (r δ h t))
      (fun a b h => congrArg u (j a b h)) y hy
  obtain ⟨e,he⟩ := matcheq (fun a : ↥(P.bag 0) => g (a.val*y)) (fun a => g a.val) cnt
  refine ⟨e,fun a => ?_⟩
  obtain ⟨δ,hδ,u,hu,z⟩ := DoubleCoset.eq.mp (he a).symm
  exact ⟨δ,hδ.1,hδ.2,u,hu,by rw [z,←mul_assoc δ (e a).val x]⟩

include hx in
theorem fits (c : Y) (hc : c ∈ T.L) : ∃ a ∈ P.bag 0, (a*x)⁻¹*(c*x) ∈ J := by
  obtain ⟨r,h,d,e⟩ := P.cover 0 c hc (T.le hc)
  exact ⟨r,P.mb.mpr ⟨h,d⟩,by simpa only [mul_one] using e 1 T.L.one_mem x hx⟩

include hx in
theorem shift (y : Y) (hy : y ∈ T.D 0) {A : Type} [AddCommMonoid A] (g : Y → A)
    (h : ∀ a ∈ T.R, ∀ b, ∀ u ∈ J, g (a*b*u) = g b) :
    (∑ a ∈ P.bag 0, g (a*y*x)) = ∑ a ∈ P.bag 0, g (a*x) := by
  obtain ⟨e,he⟩ := P.permute hx y hy
  rw [← Finset.sum_coe_sort _ (fun a => g (a*y*x)),← Finset.sum_coe_sort _ (fun a => g (a*x))]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  obtain ⟨r,hr,_,u,hu,q⟩ := he a
  rw [q,mul_assoc r (e a).val x]
  exact h _ hr _ _ hu
end Sample
end Tower
structure Repr (C J : Subgroup Y) (x : Y) where
  reps : Finset Y
  sub : ∀ a ∈ reps, a ∈ C
  fits : ∀ h ∈ C, ∃! a : ↥reps, (a.val*x)⁻¹*(h*x) ∈ J

namespace Repr
variable (C J : Subgroup Y) (x : Y)
theorem build [TopologicalSpace Y] [IsTopologicalGroup Y]
    (hc : IsCompact (C : Set Y)) (hj : IsOpen (J : Set Y)) : Nonempty (Repr C J x) := by
  classical
  let q := fun a : Y => ((a*x : Y) : Y ⧸ J)
  let U := fun a : Y => {b : Y | (a*x)⁻¹*(b*x) ∈ J}
  have ho (a) : IsOpen (U a) :=
    hj.preimage (continuous_const.mul (continuous_id.mul continuous_const))
  have he : (C : Set Y) ⊆ ⋃ a, U a := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨y,?_⟩
    change (y*x)⁻¹*(y*x) ∈ J
    rw [inv_mul_cancel]
    exact J.one_mem
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho he
  let B := q '' (C : Set Y)
  have hb : B.Finite := by
    refine (s.finite_toSet.image q).subset ?_
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp (hs hb)
    exact ⟨a,ha,QuotientGroup.eq.mpr h⟩
  letI : Finite B := Set.finite_coe_iff.mpr hb
  choose g hg eg using (fun b : ↥B => show ∃ a ∈ C, q a = b.val from b.property)
  let r := (Set.finite_range g).toFinset
  have m (a) : a ∈ r ↔ ∃ b, g b=a := (Set.finite_range g).mem_toFinset
  refine ⟨⟨r,?_,?_⟩⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := (m a).mp ha
    exact hg b
  intro t ht
  let u : ↥B := ⟨q t,t,ht,rfl⟩
  refine ⟨⟨g u,(m _).mpr ⟨u,rfl⟩⟩,QuotientGroup.eq.mp (eg u),fun b h => ?_⟩
  obtain ⟨v,e⟩ := (m _).mp b.property
  have g1 : v = u := Subtype.ext ((eg v).symm.trans ((congrArg q e).trans (QuotientGroup.eq.mpr h)))
  exact Subtype.ext (e.symm.trans (congrArg g g1))

variable {C J x}
theorem leftRel {a b s : Y} :
    (s*a*x)⁻¹*(s*b*x) ∈ J ↔ (a*x)⁻¹*(b*x) ∈ J := by
  rw [show (s*a*x)⁻¹*(s*b*x) = (a*x)⁻¹*(b*x) by group]

theorem unique (R : Repr C J x) (a b : ↥R.reps) (h : (a.val*x)⁻¹*(b.val*x) ∈ J) :
    a=b :=
  (R.fits _ (R.sub _ b.property)).unique h (by rw [inv_mul_cancel];exact J.one_mem)

theorem trans {a b c : Y} (h : a⁻¹*b ∈ J) (g : b⁻¹*c ∈ J) : a⁻¹*c ∈ J := by
  simpa only [mul_assoc,mul_inv_cancel_left] using J.mul_mem h g

theorem symm {a b : Y} (h : a⁻¹*b ∈ J) : b⁻¹*a ∈ J := by
  simpa only [mul_inv_rev,inv_inv] using J.inv_mem h

theorem sumLeft (R : Repr C J x) {s} (hs : s ∈ C) {k : Type} [AddCommMonoid k] (g : Y → k)
    (hg : ∀ a b, a⁻¹*b ∈ J → g b = g a) :
    ∑ t ∈ R.reps, g (s*t*x) = ∑ t ∈ R.reps, g (t*x) := by
  choose e he using fun a : ↥R.reps => (R.fits _ (C.mul_mem hs (R.sub _ a.property))).exists
  have i : Function.Injective e := by
    intro a b hab
    have z := he a
    rw [hab] at z
    exact R.unique _ _ (leftRel.mp (trans (symm z) (he b)))
  rw [← Finset.sum_coe_sort _ (fun t => g (s*t*x)),← Finset.sum_coe_sort _ (fun t => g (t*x))]
  exact Fintype.sum_equiv (Equiv.ofBijective _ ⟨i,Finite.surjective_of_injective i⟩) _ _
    (fun a => hg _ _ (he a))
end Repr
namespace Tower.Sample
variable {T : Tower Y} {J : Subgroup Y} {W : Finset Y} (P : Sample T J W) {x : Y}

theorem balance (hx : x ∈ W) (R : Repr T.L J x) {k : Type} [Field k] (g : Y → k)
    (hg : ∀ a b, a⁻¹*b ∈ J → g b = g a) :
    (R.reps.card : k) * (∑ a ∈ P.bag 0, g (a*x)) =
      ((P.bag 0).card : k) * ∑ t ∈ R.reps, g (t*x) := by
  have c (t) (ht : t ∈ R.reps) : (∑ a ∈ P.bag 0, g (a*t*x)) = ∑ a ∈ P.bag 0, g (a*x) := by
    obtain ⟨r,hr,er⟩ := P.fits hx _ (R.sub t ht)
    refine Eq.trans ?_ (P.sumRight (fun a => g (a*x)) hr)
    exact Finset.sum_congr rfl fun a _ => hg _ _ (Repr.leftRel.mpr er)
  have b (a) (ha : a ∈ P.bag 0) :
      (∑ t ∈ R.reps, g (a*t*x)) = ∑ t ∈ R.reps, g (t*x) :=
    R.sumLeft (P.le (P.mb.mp ha).1) g hg
  calc
    _ = ∑ t ∈ R.reps, ∑ a ∈ P.bag 0, g (a*t*x) := by
      rw [Finset.sum_congr rfl c,Finset.sum_const,nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_comm,Finset.sum_congr rfl b,Finset.sum_const,nsmul_eq_mul]

theorem idH : (P.H : Set Y) = ↑(P.bag 0) := by
  ext a
  rw [Finset.mem_coe,P.mb]
  exact ⟨fun h => ⟨h,T.le (P.le h)⟩,fun h => h.1⟩
end Tower.Sample

variable [TopologicalSpace Y] [IsTopologicalGroup Y]
open TopologicalSpace
variable [SecondCountableTopology Y]
theorem levels (K : Subgroup Y) (ho : IsOpen (K : Set Y)) (hc : IsCompact (K : Set Y))
    (s : Set Y) (hs : s ⊆ K) :
    ∃ L : ℕ → Subgroup Y, Antitone L ∧
      (∀ t, IsOpen (L t : Set Y) ∧ IsCompact (L t : Set Y) ∧ s ⊆ L t) ∧
      ∀ D : Subgroup Y, IsOpen (D : Set Y) → s ⊆ D → ∃ t, L t ≤ D := by
  obtain ⟨b,hb⟩ := (𝓝 (1 : Y)).exists_antitone_basis
  let L := fun t => Subgroup.closure ((b t ∩ K) ∪ s)
  refine ⟨L,?_,?_,?_⟩
  · intro i j e
    apply Subgroup.closure_mono
    intro a m
    exact m.imp (fun h => ⟨hb.antitone e h.1,h.2⟩) id
  · intro t
    have o : IsOpen (L t : Set Y) :=
      (L t).isOpen_of_mem_nhds (mem_of_superset (inter_mem (hb.mem t) (ho.mem_nhds K.one_mem))
        (fun _ h => Subgroup.subset_closure (Or.inl h)))
    have e : L t ≤ K := (Subgroup.closure_le _).mpr (Set.union_subset Set.inter_subset_right hs)
    exact ⟨o,hc.of_isClosed_subset ((L t).isClosed_of_isOpen o) e,
      fun _ h => Subgroup.subset_closure (Or.inr h)⟩
  intro D hD e
  obtain ⟨t,ht⟩ := hb.mem_iff.mp (hD.mem_nhds D.one_mem)
  exact ⟨t,(Subgroup.closure_le _).mpr (Set.union_subset (Set.inter_subset_left.trans ht) e)⟩

theorem densePoints (D : Subgroup Y) (hD : IsOpen (D : Set Y)) (x : Y) :
    ∃ i, (denseSeq Y i)⁻¹*x ∈ D := by
  have h : IsOpen {a : Y | a⁻¹*x ∈ D} := hD.preimage (continuous_id.inv.mul continuous_const)
  exact (denseRange_denseSeq Y).exists_mem_open h
    ⟨x,by change x⁻¹*x ∈ D;rw [inv_mul_cancel];exact D.one_mem⟩

structure Code (H D : Subgroup Y) where
  lab : Y → ℕ
  eq : ∀ x y, lab x = lab y ↔ ∃ δ ∈ H, ∃ a ∈ D, y = δ*x*a

theorem coding (H D : Subgroup Y) (hD : IsOpen (D : Set Y)) : Nonempty (Code H D) := by
  have hs : Function.Surjective (fun i => DoubleCoset.mk H D (denseSeq Y i)) := by
    intro x
    obtain ⟨i,hi⟩ := densePoints D hD (Quotient.out x)
    refine ⟨i,Eq.trans ?_ (DoubleCoset.out_eq' x)⟩
    exact DoubleCoset.eq.mpr ⟨1,H.one_mem,_,hi,by group⟩
  letI := hs.countable
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat (DoubleCoset.Quotient (H : Set Y) D)
  exact ⟨⟨fun x => j (DoubleCoset.mk H D x),fun _ _ => hj.eq_iff.trans DoubleCoset.eq⟩⟩

theorem Code.both {H D : Subgroup Y} (q : Code H D) (r : Y) (hr : r ∈ H) (y : Y) (u : Y)
    (hu : u ∈ D) : q.lab (r*y*u) = q.lab y := ((q.eq _ _).mpr ⟨r,hr,u,hu,rfl⟩).symm

theorem Code.right {H D : Subgroup Y} (q : Code H D) (x a : Y) (ha : a ∈ D) :
    q.lab (x*a) = q.lab x := by simpa only [one_mul] using q.both 1 H.one_mem x a ha

theorem Code.left {H D : Subgroup Y} (q : Code H D) (r : Y) (hr : r ∈ H) (x : Y) :
    q.lab (r*x) = q.lab x := by simpa only [mul_one] using q.both r hr x 1 D.one_mem

theorem Code.equal {H D : Subgroup Y} (q : Code H D) (a b : Y) (h : a⁻¹*b ∈ D) :
    q.lab b = q.lab a := by simpa only [mul_inv_cancel_left] using q.right a _ h
end
open TopologicalSpace UniformSpace
section
variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]

include K in
theorem plc : Countable (Place F) := by
  letI : Countable F := GRPeriods.field_countable K
  have hf (a : F) : ∀ᶠ v : Place F in cofinite, a ∈ v.val := by
    filter_upwards [integralAlmostEverywhere K a] with v h
    change Valued.v (embedLocal v a) ≤ 1 at h
    rwa [localValue,ValuationSubring.valuation_le_one_iff] at h
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun a : F => (mem_cofinite.mp (hf a)).countable)).mono ?_
  intro v _
  apply Set.mem_iUnion.mpr
  by_contra e
  have h : ∀ a : F, a ∈ v.val := fun a => by_contra fun r => e ⟨a,r⟩
  letI := v.property
  apply IsDiscreteValuationRing.not_isField v.val
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,fun {a} ha => ⟨⟨a.val⁻¹,h _⟩,?_⟩⟩
  exact Subtype.ext (mul_inv_cancel₀ (show a.val ≠ 0 from fun z => ha (Subtype.ext z)))

include K in
theorem ctE (v : Place F) (V : ValuationSubring (B F))
    (hv : V.comap (algebraMap F (B F)) = v.val) : SecondCountableTopology (E V) := by
  letI : Countable F := GRPeriods.field_countable K
  letI : Countable (B F) := Set.countable_univ_iff.mp ((Algebraic.countable F (B F)).mono
    (fun a _ => Algebra.IsAlgebraic.isAlgebraic a))
  let R := WithVal V.valuation
  letI : Countable R := (WithVal.equiv V.valuation).symm.surjective.countable
  letI : SeparableSpace (E V) :=
    ⟨⟨_,Set.countable_range _,Completion.denseRange_coe⟩⟩
  let U := fun a : F => {p : E V × E V | Valued.v (p.2-p.1) < Valued.v (emb V a)}
  have b : (uniformity (E V)).HasBasis (fun a : F => a ≠ 0) U := by
    apply (Valued.hasBasis_uniformity (E V) _).to_hasBasis
    · intro γ _
      obtain ⟨r,s,hr,hs,he⟩ := Valuation.restrict_exists_div_eq (Valued.v (R:=E V)) γ
      let z := r/s
      have hp : 0 < Valued.v z := by rw [show z = _ from rfl,map_div₀]; exact div_pos hr hs
      have ez : Valued.v.restrict z = γ.val := (map_div₀ _ r s).trans he
      obtain ⟨a,ha,he⟩ := TMA.clear v V hv z⁻¹
      have le : Valued.v (emb V a.val) ≤ Valued.v z := by
        change Valued.v (emb V a.val * z⁻¹) ≤ 1 at he
        rwa [map_mul,map_inv₀,←div_eq_mul_inv,div_le_one₀ hp] at he
      refine ⟨a.val,fun e => ha (Subtype.ext e),fun t ht => ?_⟩
      change Valued.v.restrict (t.2-t.1) < γ.val
      rw [←ez,Valuation.restrict_lt_iff]
      exact lt_of_lt_of_le ht le
    intro a ha
    refine ⟨Units.mk0 (Valued.v.restrict (emb V a)) (by simp [ha]),trivial,?_⟩
    exact fun _ h => (Valuation.restrict_lt_iff (Valued.v (R:=E V))).mp h
  letI := b.isCountablyGenerated
  exact UniformSpace.secondCountable_of_separable (E V)
end

theorem rct {ι : Type} [Countable ι] (R : ι → Type) [∀ i, TopologicalSpace (R i)]
    [∀ i, SecondCountableTopology (R i)] (U : ∀ i, Set (R i))
    (ho : ∀ i, IsOpen (U i)) : SecondCountableTopology (RestrictedProduct R U cofinite) := by
  classical
  let S := fun t : Finset ι => (↑t : Set ι)ᶜ
  have h (t) : cofinite ≤ 𝓟 (S t) := le_principal_iff.mpr (by
    rw [mem_cofinite];simpa [S] using t.finite_toSet)
  let W := fun t => Set.range (RestrictedProduct.inclusion R U (h t))
  have e (t) := RestrictedProduct.isOpenEmbedding_inclusion_principal ho (h t)
  letI : ∀ t, SecondCountableTopology ↥(W t) := fun t => by
    letI : SecondCountableTopology (RestrictedProduct R U (𝓟 (S t))) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (e t).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U:=W) (fun t => (e t).isOpen_range) ?_
  rw [Set.eq_univ_iff_forall]
  intro x
  let f := mem_cofinite.mp x.property
  refine Set.mem_iUnion.mpr ⟨f.toFinset,?_⟩
  unfold W
  rw [RestrictedProduct.range_inclusion]
  apply eventually_principal.mpr
  intro i hi
  exact by_contra fun g => hi (f.mem_toFinset.mpr g)
section
variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]
variable (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
variable (H : ∀ v, Subgroup (U I (E (V v))))
theorem ctU {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    [SecondCountableTopology k] (H : Subgroup (U I k)) : SecondCountableTopology H := by
  letI : SecondCountableTopology (M I k) := inferInstanceAs (SecondCountableTopology (I → I → k))
  letI : SecondCountableTopology (M I k)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology (U I k) :=
    Units.isClosedEmbedding_embedProduct.isEmbedding.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

include K hv in
theorem ctA (ho : ∀ v, IsOpen (Kloc V H v : Set (H v))) : SecondCountableTopology (A V H) := by
  letI : Countable (Place F) := plc K
  letI : ∀ v, SecondCountableTopology (E (V v)) := fun v => ctE K v _ (hv v)
  letI : ∀ v, SecondCountableTopology (H v) := fun v => ctU (H v)
  exact rct _ _ ho

include K hv hs in
set_option maxHeartbeats 1500000 in
theorem cuts (h : localOK σ S V H) (v : Place F) :
    IsOpen (Kloc V H v : Set (H v)) ∧ IsCompact (Kloc V H v : Set (H v)) := by
  obtain ⟨Q,hQ,_,e⟩ := TMA.setup (fun _ => 1) σ v (V v) (hv v) K 1 S H₀ hs
  have t : H v = Q := by
    ext x
    rw [h v,hQ x,inv_one]
    simp only [iso,Units.val_one,show (1 : U I (E (V v))).inv = 1 by rfl,one_mul,mul_one]
  unfold Kloc
  rw [t]
  exact e

theorem ratIff (σ : G F →* Equiv.Perm I) (x : A V H) :
    x ∈ ratSG V H σ ↔ ∃ y, desc σ y ∧ ∀ v i j, (x v).val.val i j = coeV (V v) (y i j) := by
  constructor
  · rintro ⟨y,hy,ey⟩
    exact ⟨y,(fix_eq _).mp hy,fun v i j => by rw [ey];rfl⟩
  rintro ⟨y,hy,ey⟩
  exact ⟨y,(fix_eq _).mpr hy,fun v => Matrix.ext (ey v)⟩

theorem fIff (w : I → ℤ) (x : A V H) :
    x ∈ filt V H w 0 ↔ ∀ v i j, w i ≤ w j → (x v).val.val i j = (1 : M I (E (V v))) i j := by
  constructor
  · intro h v i j e
    exact sub_eq_zero.mp (h v i j (by omega))
  intro h v i j e
  exact sub_eq_zero.mpr (h v i j (by omega))

include hs hw hp p K hv in
theorem getTower [IsTopologicalGroup (A V H)] (hl : localOK σ S V H)
    (ht : ∀ t : (B F)ˣ, ∃ y∈H₀, y.val = tor w t)
    (ho : IsOpen (σ.ker : Set (G F)))
    (hk : ∀ v, IsCompact (Kloc V H v : Set (H v))) :
    ∃ T : Tower (A V H), T.D = filt V H w ∧ T.R = ratSG V H σ ∧ IsCompact (T.L : Set (A V H)) := by
  obtain ⟨L,c,l,a⟩ := factorAll hs p hw hp K hv hl ht hk ho
  exact ⟨⟨_,bound w,_,L,l,fun _ _ e => filtr e,fun _ e => atEnd e,commLayer,a⟩,rfl,rfl,c⟩
end

end
end RadA
open RadA

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages : (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    let ok := fun (U : Set P) (a : A) => (∀ v ∈ U, a v ∈ K v) ∧ (∀ v ∉ U, a v = 1)
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) ∧
    ∃ (J₀ : ℕ → Subgroup A) (pt : ℕ → ℕ → A) (C : B₁ → Subgroup A),
      Antitone J₀ ∧
      (∀ t, IsOpen (J₀ t : Set A) ∧ IsCompact (J₀ t : Set A)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J₀ t ≤ L) ∧
      (∀ t x, ∃ i, (pt t i)⁻¹*x ∈ J₀ t) ∧
      (∀ U : Set P, ∃ L : ℕ → Subgroup A,
        (∀ t, IsOpen (L t : Set A) ∧ IsCompact (L t : Set A) ∧ ∀ a, ok U a → a ∈ L t) ∧
        ∀ D₀ : Subgroup A, IsOpen (D₀ : Set A) → (∀ a, ok U a → a ∈ D₀) → ∃ t, L t ≤ D₀) ∧
      (∀ b, IsCompact (C b : Set A) ∧ (∀ a ∈ C b, N b a) ∧
        ∀ y, N b y → ∃ δ, rat δ ∧ N b δ ∧ ∃ a ∈ C b, y = δ*a) ∧
      ∀ D₀ : Subgroup A, IsOpen (D₀ : Set A) →
      ∃ (lab : A → ℕ) (reps : ℕ → A → Finset A)
        (T : B₁ → A → Finset A) (S₀ : B₁ → Finset A → Finset A),
        (∀ x y, lab x = lab y ↔ ∃ δ, rat δ ∧ ∃ a ∈ D₀, y = δ*x*a) ∧
        (∀ x, ∀ a ∈ D₀, lab (x*a) = lab x) ∧
        (∀ δ, rat δ → ∀ x, lab (δ*x) = lab x) ∧
        (∀ t g, (∀ a ∈ reps t g, a ∈ J₀ t) ∧
          ∀ h ∈ J₀ t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g) ∈ D₀) ∧
        (∀ b x, (∀ a ∈ T b x, a ∈ C b) ∧
          ∀ h ∈ C b, ∃! a : ↥(T b x), (a.val*x)⁻¹*(h*x) ∈ D₀) ∧
        ∀ b W, (S₀ b W).Nonempty ∧ (∀ a ∈ S₀ b W, N b a) ∧
          (∃ L : Subgroup A, L ≤ C b ∧ (L : Set A) = (S₀ b W : Set A)) ∧
          ∀ x ∈ W,
            (∀ h ∈ C b, ∃ a ∈ S₀ b W, (a*x)⁻¹*(h*x) ∈ D₀) ∧
            ∀ y, N b y →
              (∃ e : Equiv.Perm ↥(S₀ b W), ∀ a : ↥(S₀ b W), ∃ δ, rat δ ∧ N b δ ∧
                ∃ u ∈ D₀, a.val*y*x = δ*(e a).val*x*u) ∧
              ∀ (k : Type) [Field k] (f : ℕ → k),
                (∑ a ∈ S₀ b W, f (lab (a*y*x))) = (∑ a ∈ S₀ b W, f (lab (a*x))) ∧
                ((T b x).card : k) * (∑ a ∈ S₀ b W, f (lab (a*y*x))) =
                  ((S₀ b W).card : k) * (∑ a ∈ T b x, f (lab (a*x)))) := by
  classical
  intro p n r _ F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix hn hg hm ho hp hv H K A rat rad hl hk
  change Place F → ValuationSubring (TMA.B F) at V
  change ∀ v : Place F, Subgroup (TMA.U (Fin n) (TMA.E (V v))) at H
  have ek : K = Kloc V H := by
    funext v
    ext x
    rw [hk]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  subst K
  intro B₁ N ok
  have cg : ∀ x, x ∈ G ↔ ICv.good S x := hg
  have ch : localOK σ S V H := by
    intro v x
    refine (hl v x).trans ?_
    apply and_congr_right
    intro _
    unfold loc
    apply Iff.of_eq
    apply congrArg (fun s => x.val ∈ closure s)
    ext y
    apply exists_congr
    intro u
    exact and_congr (fix_eq _).symm Matrix.ext_iff
  have hcut := cuts cg (ZMod p) V hv H ch
  refine ⟨hcut,?_⟩
  have h1 := fun v => (hcut v).1
  have h2 := fun v => (hcut v).2
  letI : Fact (∀ v, IsOpen (Kloc V H v : Set (H v))) := ⟨h1⟩
  letI : IsTopologicalGroup (TMA.A V H) := inferInstance
  letI : SecondCountableTopology (TMA.A V H) := ctA (ZMod p) V hv H h1
  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let Q := boxSG V H
  have qo := boxOp V H h1
  have qc := boxCp V H h2
  obtain ⟨J₀,aj,cj,hj⟩ := levels Q qo qc ∅ (Set.empty_subset _)
  have ht (b : B₁) : ∀ t : Bˣ, ∃ y ∈ G, y.val = tor (deg b.val) t :=
    dg w b.val hm.2.2.2.2.1
  choose L eL rL cL using fun b : B₁ =>
    getTower cg p (w:=deg b.val) b.property.1 hp (ZMod p) V hv H ch (ht b) ho h2
  have rl (b : B₁) (x : A) : x ∈ (L b).R ↔ rat x := by
    rw [rL]
    exact ratIff V H σ x
  have dl (b : B₁) (x : A) : x ∈ (L b).D 0 ↔ N b x := by
    rw [eL]
    exact fIff V H _ x
  refine ⟨J₀,fun _ => TopologicalSpace.denseSeq (TMA.A V H),fun b => (L b).L,aj,fun t => ⟨(cj t).1,(cj t).2.1⟩,
    fun D h => hj D h (Set.empty_subset _),fun t => densePoints (J₀ t) (cj t).1,?_,?_,?_⟩
  · intro U
    have s : {x : TMA.A V H | ok U x} ⊆ (Q : Set (TMA.A V H)) := by
      intro x h v
      by_cases e : v ∈ U
      · exact h.1 v e
      rw [show x v = 1 from h.2 v e]
      exact (Kloc V H v).one_mem
    obtain ⟨L',_,c,e⟩ := levels Q qo qc _ s
    exact ⟨L',fun t => ⟨(c t).1,(c t).2.1,fun a ha => (c t).2.2 ha⟩,fun D h h' =>
      e D h (fun a ha => h' a ha)⟩
  · intro b
    refine ⟨cL b,fun a h => (dl _ _).mp ((L b).le h),fun y h => ?_⟩
    obtain ⟨δ,hδ,dδ,z,hz,_,e⟩ := (L b).factor 0 y ((dl _ _).mpr h)
    exact ⟨δ,(rl _ _).mp hδ,(dl _ _).mp dδ,z,hz,e⟩
  intro D₀ hD
  change Subgroup (TMA.A V H) at D₀
  change IsOpen (D₀ : Set (TMA.A V H)) at hD
  obtain ⟨q⟩ := coding (ratSG V H σ) D₀ hD
  let reps := fun t x => Classical.choice (RadA.Repr.build (J₀ t) D₀ x (cj t).2.1 hD)
  let R := fun b x => Classical.choice (RadA.Repr.build (L b).L D₀ x (cL b) hD)
  have ns (b) (W) : Nonempty ((L b).Sample D₀ W) := by
    apply (L b).samples D₀ W (cL b) _ _ hD
    · rw [eL]
      exact filtClosed V H _
    · rw [eL]
      exact finiteHere p V H _
  let Z₀ := fun b W => Classical.choice (ns b W)
  refine ⟨q.lab,fun t x => (reps t x).reps,fun b x => (R b x).reps,
    fun b W => (Z₀ b W).bag 0,?_,q.right,fun δ hr => q.left δ ((ratIff _ _ _ _).mpr hr),
    fun t x => ⟨(reps t x).sub,(reps t x).fits⟩,fun b x => ⟨(R b x).sub,(R b x).fits⟩,?_⟩
  · intro x y
    refine (q.eq x y).trans ?_
    exact exists_congr fun δ => and_congr (ratIff _ _ _ _) Iff.rfl
  intro b W
  let C := Z₀ b W
  refine ⟨C.non 0,fun a h => (dl b a).mp (C.mb.mp h).2,⟨C.H,C.le,C.idH⟩,fun x hx =>
    ⟨C.fits hx,fun y hy => ?_⟩⟩
  have dy := (dl b y).mpr hy
  obtain ⟨e,he⟩ := C.permute hx y dy
  refine ⟨⟨e,fun a => ?_⟩,?_⟩
  · obtain ⟨δ,hδ,dδ,u,hu,e'⟩ := he a
    exact ⟨δ,(rl _ _).mp hδ,(dl _ _).mp dδ,u,hu,e'⟩
  intro k _ f
  let g := fun a => f (q.lab a)
  have sh := C.shift hx y dy g (fun a ha t u hu => congrArg f (q.both a
    (by rw [←rL b];exact ha) t u hu))
  refine ⟨sh,?_⟩
  exact (congrArg (fun z : k => ((R b x).reps.card : k)*z) sh).trans
    (C.balance hx (R b x) g (fun a b h => congrArg f (q.equal a b h)))
