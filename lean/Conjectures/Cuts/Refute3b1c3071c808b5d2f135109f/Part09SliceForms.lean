import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part08DupJumpAxis

/- SliceForms -/
section
noncomputable section
namespace MaxFive

namespace SliceCore

def gap (π : Equiv.Perm (Fin 5)) : Form X where
  toFun x := x (π 0) + x (π 1) - (x (π 2) + x (π 3))
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def spare (π : Equiv.Perm (Fin 5)) (α β : ℝ) : Form X where
  toFun x := x (π 4) - (x (π 0) + x (π 1) + x (π 2) + x (π 3))/4 -
    α*((x (π 0)-x (π 1))/2) - β*((x (π 2)-x (π 3))/2)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem gap_apply (π : Equiv.Perm (Fin 5)) (x : X) :
    gap π x = x (π 0) + x (π 1) - (x (π 2) + x (π 3)) := rfl

theorem spare_apply (π : Equiv.Perm (Fin 5)) (α β : ℝ) (x : X) :
    spare π α β x = x (π 4) - (x (π 0) + x (π 1) + x (π 2) + x (π 3))/4 -
      α*((x (π 0)-x (π 1))/2) - β*((x (π 2)-x (π 3))/2) := rfl

variable {u v : Form X} {π : Equiv.Perm (Fin 5)} {α β : ℝ} {f : X → ℝ}

theorem Shape.zero (h : Shape u v π α β) (x : X) (hu : u x = 0) (hv : v x = 0) :
    gap π x = 0 ∧ spare π α β x = 0 := by
  obtain ⟨c,s,t,a,b,d,e,g⟩ := (h x).mp ⟨hu,hv⟩
  rw [gap_apply,spare_apply,a,b,d,e,g]
  constructor <;> ring

theorem Shape.repeated (h : Shape u v π 1 0) :
    Shape u v ((Equiv.swap (0 : Fin 5) 4).trans π) 1 0 := by
  intro x
  change u x = 0 ∧ v x = 0 ↔ ∃ c s t : ℝ, x (π 4) = c + s ∧ x (π 1) = c - s ∧
    x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 0) = c + 1*s + 0*t
  rw [h x]
  simp only [one_mul,zero_mul,add_zero]
  constructor <;> rintro ⟨c,s,t,a,b,d,e,g⟩ <;> exact ⟨c,s,t,g,b,d,e,a⟩

private theorem center (y : X) (h : y (π 0) + y (π 1) = y (π 2) + y (π 3))
    (hs : ∀ s t : ℝ, y (π 4) + α*s + β*t ≤
      max (max (y (π 0)+s) (y (π 1)-s)) (max (y (π 2)+t) (y (π 3)-t))) :
    spare π α β y ≤ 0 := by
  let p := (y (π 1)-y (π 0))/2
  let q := (y (π 3)-y (π 2))/2
  have hi : y (π 4) + α*p + β*q ≤ (y (π 0)+y (π 1))/2 := by
    refine (hs p q).trans (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;>
      dsimp only [p,q] <;> linarith only [h]
  dsimp only [p,q] at hi
  rw [spare_apply]
  linarith only [hi,h]

/-- On the reference translate choose the higher intercept whenever two
slope labels coincide. This retains both the balance and the spare bound. -/
theorem calibrate (hf : Shallow f) (sh : Shape u v π α β)
    (hb : 0 ≤ β) (hba : β ≤ α) (hs : α + β ≤ 1) (y : X)
    (h : ∀ w, u w = u y → v w = v y → peak5 w = f w) :
    ∃ ρ, Shape u v ρ α β ∧ gap ρ y = 0 ∧ spare ρ α β y ≤ 0 := by
  have res := flat hf sh hb hba hs y h
  rcases lt_or_eq_of_le (show α ≤ 1 by linarith only [hb,hs]) with ha|ha
  · obtain ⟨eq,hi⟩ := res.1 ha
    exact ⟨π,sh,sub_eq_zero.mpr eq,center y eq hi⟩
  have hzero : β = 0 := by linarith only [ha,hb,hs]
  have eq := res.2 ha
  subst α β
  rcases le_total (y (π 4)) (y (π 0)) with left|right
  · rw [max_eq_left left] at eq
    refine ⟨π,sh,sub_eq_zero.mpr eq,?_⟩
    rw [spare_apply]
    linarith only [left,eq]
  · rw [max_eq_right right] at eq
    refine ⟨_,sh.repeated,sub_eq_zero.mpr eq,?_⟩
    rw [spare_apply]
    change y (π 0) - (y (π 4) + y (π 1) + y (π 2) + y (π 3))/4 -
      1*((y (π 4)-y (π 1))/2) - 0*((y (π 2)-y (π 3))/2) ≤ 0
    linarith only [right,eq]

theorem factor (F : Form X) (d y : X) (ud : u d = 1) (vd : v d = 0)
    (uy : u y = 0) (vy : v y = -1) (h : ∀ w, u w = 0 → v w = 0 → F w = 0)
    (x : X) : F x = F d * u x - F y * v x := by
  let w := x - u x • d + v x • y
  have uw : u w = 0 := by simp [w,ud,uy]
  have vw : v w = 0 := by simp [w,vd,vy]
  have hz := h w uw vw
  simp only [w,map_add,map_sub,map_smul,smul_eq_mul] at hz
  linarith only [hz]

theorem orient (sh : Shape u v π α β) (bound : |α|+|β| ≤ 1)
    (d y : X) (ud : u d = 1) (vd : v d = 0) (uy : u y = 0) (vy : v y = -1)
    (eq : gap π y = 0) (low : spare π α β y ≤ 0) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (a b : ℝ), |a|+|b| ≤ 1 ∧ Shape u v ρ a b ∧
      gap ρ y = 0 ∧ spare ρ a b y ≤ 0 ∧ 0 < gap ρ d := by
  have nz : gap π d ≠ 0 := by
    intro e
    have bad := factor (gap π) d y ud vd uy vy (fun w hw kw => (sh.zero w hw kw).1)
      (tuple π 1 0 0 0 0)
    rw [e,eq,zero_mul,zero_mul,sub_zero] at bad
    norm_num [gap_apply,tuple] at bad
  rcases lt_or_gt_of_ne nz with hn|hp
  · let ρ := ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans π
    have swap (x : X) : gap ρ x = -gap π x := by
      change x (π 2) + x (π 3) - (x (π 0) + x (π 1)) = -gap π x
      rw [gap_apply,neg_sub]
    have same : spare ρ β α y = spare π α β y := by
      rw [spare_apply,spare_apply]
      change y (π 4) - (y (π 2) + y (π 3) + y (π 0) + y (π 1))/4 -
        β*((y (π 2)-y (π 3))/2) - α*((y (π 0)-y (π 1))/2) = _
      ring
    exact ⟨ρ,β,α,by rw [add_comm]; exact bound,sh.exchange,by rw [swap,eq,neg_zero],
      same.trans_le low,by rw [swap]; exact neg_pos.mpr hn⟩
  exact ⟨π,α,β,bound,sh,eq,low,hp⟩

end SliceCore

/-- Coordinates adapted to a negative half of the hyperplane u = 0. -/
structure Slice (u v : Form X) where
  π : Equiv.Perm (Fin 5)
  α : ℝ
  β : ℝ
  a : ℝ
  κ : ℝ
  b : ℝ
  a_pos : 0 < a
  kappa_pos : 0 < κ
  diamond : |α| + |β| ≤ 1
  gap : ∀ x : X, x (π 0) + x (π 1) - (x (π 2) + x (π 3)) = 4 * a * u x
  read_v : ∀ x : X, v x = u x * b + SliceCore.spare π α β x * κ

namespace SliceCore

theorem assemble {u v : Form X} {π : Equiv.Perm (Fin 5)} {α β : ℝ}
    (sh : Shape u v π α β) (bound : |α|+|β| ≤ 1)
    (d y : X) (ud : u d = 1) (vd : v d = 0) (uy : u y = 0) (vy : v y = -1)
    (eq : gap π y = 0) (low : spare π α β y ≤ 0) (pos : 0 < gap π d) :
    Nonempty (Slice u v) := by
  have g (x : X) : gap π x = gap π d * u x := by
    rw [factor (gap π) d y ud vd uy vy (fun w hw kw => (sh.zero w hw kw).1) x,eq,
      zero_mul,sub_zero]
  let F := spare π α β
  have r := factor F d y ud vd uy vy (fun w hw kw => (sh.zero w hw kw).2)
  have neg : F y < 0 := by
    refine lt_of_le_of_ne low ?_
    intro e
    let z := tuple π 0 0 0 0 1
    have uz : u z = 0 := by
      have hz : gap π z = 0 := by simp [z,gap_apply,tuple]
      rw [g] at hz
      exact (mul_eq_zero.mp hz).resolve_left pos.ne'
    have fz : F z = 1 := by simp [F,z,spare_apply,tuple]
    have bad := r z
    change F y = 0 at e
    rw [uz,e,mul_zero,zero_mul,sub_zero] at bad
    exact one_ne_zero (fz.symm.trans bad)
  let k := -(F y)⁻¹
  have hk : 0 < k := neg_pos.mpr (inv_lt_zero.mpr neg)
  refine ⟨π,α,β,gap π d / 4,k,-F d * k,by positivity,hk,bound,?_,?_⟩
  · intro x
    change gap π x = _
    rw [g]
    ring
  · intro x
    change v x = u x * (-F d * k) + F x * k
    rw [r x]
    dsimp only [k]
    have hn := neg.ne
    field_simp
    ring

end SliceCore

open SliceCore in
theorem Shallow.half_slice {f : X → ℝ} (hf : Shallow f) (u v : Form X)
    (hu : u unit5 = 0) (hv : v unit5 = 0)
    (free : ∀ a b : ℝ, ∃ x : X, u x = a ∧ v x = b)
    (h : ∀ x, u x = 0 → v x < 0 → peak5 x = f x) : Nonempty (Slice u v) := by
  obtain ⟨y,uy,vy⟩ := free 0 (-1)
  obtain ⟨d,ud,vd⟩ := free 1 0
  have ker (x : X) (ux : u x = 0) (vx : v x = 0) : peak5 x = f x := by
    apply close_ray hf x y
    intro t ht
    exact h _ (by simp [ux,uy]) (by simp [vx,vy,ht])
  obtain ⟨π,α,β,hb,hba,hs,sh⟩ := shape hf u v hu hv ker
  have bound : |α|+|β| ≤ 1 := by
    rw [abs_of_nonneg (hb.trans hba),abs_of_nonneg hb]
    exact hs
  obtain ⟨ρ,sh',eq,low⟩ := calibrate hf sh hb hba hs y
    (fun w uw vw => h w (uw.trans uy) (by rw [vw,vy]; norm_num))
  obtain ⟨σ,a,b,bd,sh'',eq',low',pos⟩ := orient sh' bound d y ud vd uy vy eq low
  exact assemble sh'' bd d y ud vd uy vy eq' low' pos

end MaxFive
end
end

/- TwinCases -/
section
noncomputable section
namespace MaxFive
namespace Twin
variable {m : Twin}

structure TwoInside (m : Twin) (a b : ℝ) : Prop extends Rectangle m a b where
  left : 0 < a
  right : 0 < b
  left_lt : a < 1
  right_lt : b < 1

structure OneInside (m : Twin) (a : ℝ) : Prop extends Rectangle m a 0 where
  pos : 0 < a
  lt : a < 1

structure Equal (m : Twin) : Prop extends Parallel m 1 1 where

structure Border (m : Twin) (a : ℝ) : Prop extends Parallel m a a where
  pos : 0 < a
  lt : a < 1

structure Interior (m : Twin) (a t : ℝ) : Prop extends Parallel m a t where
  lt : a < t

theorem Rectangle.not_corner (h : m.Rectangle 0 0) : False :=
  m.shAp.no_cone_peak _ _ m.u.w_unit m.v.w_unit h.free (h.cone_peak rfl rfl)

theorem OneInside.slice {a : ℝ} (h : m.OneInside a) : Nonempty (Slice m.u.w m.v.w) :=
  m.shAp.half_slice _ _ m.u.w_unit m.v.w_unit h.free (h.half_peak h.pos h.lt rfl)

theorem TwoInside.vanish {a b : ℝ} (h : m.TwoInside a b) (x : X)
    (hu : m.u.w x = 0) (hv : m.v.w x = 0) :
    m.u.g x = 0 ∧ m.v.g x = 0 ∧ m.u.signedB x = 0 ∧ m.v.signedB x = 0 := by
  obtain ⟨p,q⟩ := h.both_interior h.left h.left_lt h.right h.right_lt hu hv
  have h₁ : m.u.w (-x) = 0 := by simp [hu]
  have h₂ : m.v.w (-x) = 0 := by simp [hv]
  obtain ⟨r,s⟩ := h.both_interior h.left h.left_lt h.right h.right_lt h₁ h₂
  refine ⟨p,q,?_,?_⟩
  · rw [PairGate.signedB_apply, PairGate.b_apply, m.u.minus_eq _ h₁,p,r,sub_zero,mul_zero]
  · rw [PairGate.signedB_apply, PairGate.b_apply, m.v.minus_eq _ h₂,q,s,sub_zero,mul_zero]

lemma TwoInside.ker_iff {a b : ℝ} (h : m.TwoInside a b) (x : X) :
    x ∈ m.oddData.V ↔ m.u.w x = 0 ∧ m.v.w x = 0 := by
  let f := m.u.w.prod m.v.w
  have l : f.ker ≤ m.oddData.V := by
    intro y hy
    have hy' := LinearMap.mem_ker.mp hy
    rw [m.oddData.mem_V]
    exact (h.vanish y (congrArg Prod.fst hy') (congrArg Prod.snd hy')).2.2
  have dim := f.finrank_range_add_finrank_ker
  have hi := f.range.finrank_le
  simp only [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod,
    Module.finrank_self] at dim hi
  have e : f.ker = m.oddData.V := Submodule.eq_of_le_of_finrank_le l (by
    rw [m.oddData.finrank_V]
    omega)
  rw [← e, LinearMap.mem_ker]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

/-- A case analysis with the corner and the rank-zero case removed. -/
theorem cases_of_twin (m : Twin)
    (single : Single → False)
    (equal : ∀ n : Twin, n.Equal → False)
    (endpt : ∀ n : Twin, n.Parallel 0 0 → False)
    (border : ∀ (n : Twin) (a : ℝ), n.Border a → False)
    (inside : ∀ (n : Twin) (a t : ℝ), n.Interior a t → False)
    (one : ∀ (n : Twin) (a : ℝ), n.OneInside a → False)
    (two : ∀ (n : Twin) (a b : ℝ), n.TwoInside a b → False) : False := by
  rcases m.split_cases with ⟨s⟩|⟨n,a,t,h⟩|⟨n,a,b,h,ha,hb⟩
  · exact s.elim single
  · rcases lt_or_eq_of_le h.threshold with ht|rfl
    · exact inside n a t ⟨h,ht⟩
    rcases lt_or_eq_of_le h.hi with k|rfl
    · rcases lt_or_eq_of_le h.lo with l|e
      · exact border n a ⟨h,l,k⟩
      subst a
      exact endpt n h
    exact equal n ⟨h⟩
  · rcases lt_or_eq_of_le h.lo with hu|hu
    · rcases lt_or_eq_of_le h.lo' with hv|hv
      · exact two n a b ⟨h,hu,hv,ha,hb⟩
      subst b
      exact one n a ⟨h,hu,ha⟩
    subst a
    rcases lt_or_eq_of_le h.lo' with hv|hv
    · exact one n.swap b ⟨h.swap,hv,hb⟩
    subst b
    exact h.not_corner

end Twin
end MaxFive
end
end

/- Slice -/
section
noncomputable section

namespace MaxFive.Slice

open SliceCore

variable {u v : Form X} (C : Slice u v)

def x (c t p q z : ℝ) : X :=
  tuple C.π (c + (C.a*t + p)) (c + (C.a*t - p))
    (c + (-(C.a*t) + q)) (c + (-(C.a*t) - q))
    (c + (z + C.α*p + C.β*q))

theorem ext {w r : X} (h0 : w (C.π 0) = r (C.π 0)) (h1 : w (C.π 1) = r (C.π 1))
    (h2 : w (C.π 2) = r (C.π 2)) (h3 : w (C.π 3) = r (C.π 3))
    (h4 : w (C.π 4) = r (C.π 4)) : w = r := by
  funext i
  obtain ⟨k,rfl⟩ := C.π.surjective i
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem x0 (c t p q z : ℝ) : C.x c t p q z (C.π 0) = c + (C.a*t + p) := by simp [x,tuple]
theorem x1 (c t p q z : ℝ) : C.x c t p q z (C.π 1) = c + (C.a*t - p) := by simp [x,tuple]
theorem x2 (c t p q z : ℝ) : C.x c t p q z (C.π 2) = c + (-(C.a*t) + q) := by simp [x,tuple]
theorem x3 (c t p q z : ℝ) : C.x c t p q z (C.π 3) = c + (-(C.a*t) - q) := by simp [x,tuple]
theorem x4 (c t p q z : ℝ) :
    C.x c t p q z (C.π 4) = c + (z + C.α*p + C.β*q) := by simp [x,tuple]

theorem x_zero : C.x 0 0 0 0 0 = 0 := by apply C.ext <;> simp [x,tuple]

theorem x_add (c t p q z c' t' p' q' z' : ℝ) :
    C.x (c+c') (t+t') (p+p') (q+q') (z+z') = C.x c t p q z + C.x c' t' p' q' z' := by
  apply C.ext <;> simp [x,tuple] <;> ring

theorem x_smul (r c t p q z : ℝ) :
    C.x (r*c) (r*t) (r*p) (r*q) (r*z) = r • C.x c t p q z := by
  apply C.ext <;> simp [x,tuple] <;> ring

theorem x_neg (c t p q z : ℝ) :
    -C.x c t p q z = C.x (-c) (-t) (-p) (-q) (-z) := by
  simpa using (C.x_smul (-1) c t p q z).symm

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def xLin (c t p q z : Form E) : E →ₗ[ℝ] X where
  toFun w := C.x (c w) (t w) (p w) (q w) (z w)
  map_add' w r := by simp only [map_add,C.x_add]
  map_smul' a w := by simp only [map_smul,smul_eq_mul,RingHom.id_apply,C.x_smul]

theorem xLin_apply (c t p q z : Form E) (w : E) :
    C.xLin c t p q z w = C.x (c w) (t w) (p w) (q w) (z w) := rfl

theorem u_x (c t p q z : ℝ) : u (C.x c t p q z) = t := by
  have h := C.gap (C.x c t p q z)
  rw [C.x0,C.x1,C.x2,C.x3] at h
  apply mul_left_cancel₀ C.a_pos.ne'
  linarith only [h]

theorem spare_x (c t p q z : ℝ) : SliceCore.spare C.π C.α C.β (C.x c t p q z) = z := by
  rw [spare_apply,C.x0,C.x1,C.x2,C.x3,C.x4]
  ring

theorem v_x (c t p q z : ℝ) : v (C.x c t p q z) = t*C.b + z*C.κ := by
  rw [C.read_v,C.u_x,C.spare_x]

theorem x_mem (c t p q z : ℝ) :
    u (C.x c t p q z) = 0 ∧ v (C.x c t p q z) = 0 ↔ t = 0 ∧ z = 0 := by
  rw [C.u_x,C.v_x]
  constructor
  · rintro ⟨rfl,h⟩
    rw [zero_mul,zero_add] at h
    exact ⟨rfl,(mul_eq_zero.mp h).resolve_right C.kappa_pos.ne'⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem x_surjective (w : X) : ∃ c t p q z : ℝ, C.x c t p q z = w := by
  let c := (w (C.π 0) + w (C.π 1) + w (C.π 2) + w (C.π 3)) / 4
  let p := (w (C.π 0) - w (C.π 1)) / 2
  let q := (w (C.π 2) - w (C.π 3)) / 2
  refine ⟨c,u w,p,q,w (C.π 4)-c-C.α*p-C.β*q,?_⟩
  apply C.ext
  · rw [C.x0]; dsimp only [c,p]; linarith only [C.gap w]
  · rw [C.x1]; dsimp only [c,p]; linarith only [C.gap w]
  · rw [C.x2]; dsimp only [c,q]; linarith only [C.gap w]
  · rw [C.x3]; dsimp only [c,q]; linarith only [C.gap w]
  · rw [C.x4]; ring

def D : X := C.x 0 1 0 0 0
def P : X := C.x 0 0 1 0 0
def Q : X := C.x 0 0 0 1 0
def Z : X := C.x 0 0 0 0 1

theorem x_expand (c t p q z : ℝ) :
    C.x c t p q z = c • unit5 + t • C.D + p • C.P + q • C.Q + z • C.Z := by
  have diag : C.x c 0 0 0 0 = c • unit5 := by
    apply C.ext <;> simp [x,tuple,unit5]
  rw [← diag,D,P,Q,Z,← C.x_smul,← C.x_smul,← C.x_smul,← C.x_smul,
    ← C.x_add,← C.x_add,← C.x_add,← C.x_add]
  simp

theorem Z_eq : C.Z = Pi.single (C.π 4) 1 := by
  apply C.ext <;> norm_num [Z,x,tuple,Pi.single_apply]

theorem u_Z : u C.Z = 0 := C.u_x 0 0 0 0 1
theorem v_Z : v C.Z = C.κ := by simp [Z,C.v_x]
theorem v_Z_pos : 0 < v C.Z := C.kappa_pos.trans_eq C.v_Z.symm
theorem u_D : u C.D = 1 := C.u_x 0 1 0 0 0
theorem v_D : v C.D = C.b := by simp [D,C.v_x]
theorem u_P : u C.P = 0 := C.u_x 0 0 1 0 0
theorem u_Q : u C.Q = 0 := C.u_x 0 0 0 1 0
theorem v_P : v C.P = 0 := by simp [P,C.v_x]
theorem v_Q : v C.Q = 0 := by simp [Q,C.v_x]

theorem peak_x (c t p q z : ℝ) :
    peak5 (C.x c t p q z) =
      c + max (max (C.a*t + |p|) (-(C.a*t) + |q|)) (z + C.α*p + C.β*q) := by
  rw [peak_perm C.π,C.x0,C.x1,C.x2,C.x3,C.x4]
  simp only [sub_eq_add_neg,max_add_add_left,abs_eq_max_neg]

theorem peak_neg_x (c t p q z : ℝ) :
    peak5 (-C.x c t p q z) =
      -c + max (max (-(C.a*t) + |p|) (C.a*t + |q|)) (-z - C.α*p - C.β*q) := by
  rw [C.x_neg,C.peak_x]
  simp only [abs_neg,mul_neg,neg_neg,sub_eq_add_neg]

theorem spare_bound (p q : ℝ) : |C.α*p + C.β*q| ≤ max |p| |q| := by
  let M := max |p| |q|
  have hp : |p| ≤ M := le_max_left _ _
  have hq : |q| ≤ M := le_max_right _ _
  calc
    _ ≤ |C.α*p| + |C.β*q| := abs_add_le _ _
    _ ≤ |C.α| * M + |C.β| * M := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ = (|C.α| + |C.β|) * M := (add_mul _ _ _).symm
    _ ≤ M := mul_le_of_le_one_left ((abs_nonneg _).trans hp) C.diamond

theorem peak_half (c p q z : ℝ) (hz : z ≤ 0) :
    peak5 (C.x c 0 p q z) = c + max |p| |q| := by
  rw [C.peak_x,mul_zero,neg_zero,zero_add,zero_add]
  exact congrArg (c + ·) (max_eq_left (by linarith only [hz,(abs_le.mp (C.spare_bound p q)).2]))

theorem spare_le (w : X) (hu : u w = 0) (hv : v w ≤ 0) :
    w (C.π 4) ≤ max (max (w (C.π 0)) (w (C.π 1))) (max (w (C.π 2)) (w (C.π 3))) := by
  obtain ⟨c,t,p,q,z,rfl⟩ := C.x_surjective w
  rw [C.u_x] at hu
  subst t
  rw [C.v_x,zero_mul,zero_add] at hv
  have hz : z ≤ 0 := le_of_not_gt fun pos => hv.not_gt (mul_pos pos C.kappa_pos)
  have upper := peak5_ge (C.x c 0 p q z) (C.π 4)
  rw [C.peak_half c p q z hz] at upper
  rw [C.x0,C.x1,C.x2,C.x3]
  simpa only [mul_zero,neg_zero,sub_eq_add_neg,zero_add,max_add_add_left,abs_eq_max_neg] using upper

theorem spare (w : X) (hu : u w = 0) (hv : v w < 0) :
    w (C.π 4) ≤ max (max (w (C.π 0)) (w (C.π 1))) (max (w (C.π 2)) (w (C.π 3))) :=
  C.spare_le w hu hv.le

end MaxFive.Slice
end
end

/- RectSameCore -/
section
noncomputable section
namespace MaxFive.Rect

abbrev Y := ℝ × ℝ × ℝ

def D (a : ℝ) (x : Y) :=
  max (|x.1 + x.2.1| + a * x.2.2) (|x.1 - x.2.1| - a * x.2.2)

structure Same (a s : ℝ) where
  R : Y → ℝ
  H : Y → ℝ
  Z : Y → ℝ
  shR : Shallow R
  shH : Shallow H
  shZ : Shallow Z
  eq : ∀ x, D a x = R x + s * rel (H x) - s * rel (Z x)
  r0 : ∀ u v, R (u,v,0) = D a (u,v,0)
  h0 : ∀ u v, H (u,v,0) = 0
  z0 : ∀ u v, Z (u,v,0) ≤ 0
  hp : ∀ u v, 0 < H (u,v,1)
  hn : ∀ u v, H (u,v,-1) < 0

structure Mixed (a s : ℝ) where
  R : Y → ℝ
  H : Y → ℝ
  Z : Y → ℝ
  shR : Shallow R
  shH : Shallow H
  shZ : Shallow Z
  eq : ∀ x, D a x = R x + s * rel (H x) + s * rel (Z x)
  r0 : ∀ u v, R (u,v,0) = D a (u,v,0)
  h0 : ∀ u v, H (u,v,0) = 0
  z0 : ∀ u v, Z (u,v,0) ≤ 0

structure Aux (a θ : ℝ) (S : Same a (-1)) where
  P : Y → ℝ
  shP : Shallow P
  p0 : ∀ u v, P (u,v,0) ≤ 0
  eq : ∀ x, D a x = S.R x - θ * x.2.2 - rel (S.H x - x.2.2) - rel (P x)

def Bound (a : ℝ) (Z : Y → ℝ) : Prop :=
  (∀ x, Z x = 0) ∨
    (∀ u v, Z (u,v,0) + Z (-u,-v,0) ≤ -2 * D a (u,v,0))

end MaxFive.Rect
end
end

/- RectOneBase -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive
namespace Slice
variable {u v : Form X} (C : Slice u v)

/-- Tangent coordinates at the negative spare axis. -/
def ray : Rect.Y →ₗ[ℝ] X where
  toFun y := C.x 0 y.2.2 (y.1+y.2.1) (y.1-y.2.1) 0
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add]
    rw [← C.x_add]
    congr 1 <;> ring
  map_smul' r y := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
    rw [← C.x_smul]
    congr 1 <;> ring

theorem ray_apply (y : Rect.Y) : C.ray y = C.x 0 y.2.2 (y.1+y.2.1) (y.1-y.2.1) 0 := rfl

theorem ray_u (y : Rect.Y) : u (C.ray y) = y.2.2 := by rw [C.ray_apply,C.u_x]

theorem ray_v (y : Rect.Y) : v (C.ray y) = y.2.2 * C.b := by
  rw [C.ray_apply,C.v_x,zero_mul,add_zero]

theorem ray_near (y : Rect.Y) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, v (-C.Z + r • C.ray y) < 0 :=
  ((Jet.lin v).tendsto (C.ray y)).eventually_lt_const
    (by rw [map_neg]; exact neg_neg_of_pos C.v_Z_pos)

theorem ray_u_at (y : Rect.Y) (r : ℝ) :
    u (-C.Z + r • C.ray y) = r * y.2.2 := by
  rw [map_add,map_neg,C.u_Z,neg_zero,zero_add,map_smul,C.ray_u,smul_eq_mul]

def RayJet (f : X → ℝ) (g : Rect.Y → ℝ) : Prop :=
  ∀ y, ∀ᶠ r : ℝ in 𝓝[>] 0, f (-C.Z + r • C.ray y) = f (-C.Z) + r * g y

theorem rayJet_of_jet {f D : X → ℝ} (hj : Jet f (-C.Z) D) :
    C.RayJet f (fun y => D (C.ray y)) := fun y => hj (C.ray y)

theorem rayJet_sub {f g : X → ℝ} {p q : Rect.Y → ℝ} (hf : C.RayJet f p)
    (hg : C.RayJet g q) (c : ℝ) (h : ∀ x, f x - g x = c * u x) (y : Rect.Y) :
    p y = q y + c * y.2.2 := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hp,hq⟩ := (pos.and ((hf y).and (hg y))).exists
  have h1 := h (-C.Z + r • C.ray y)
  have h0 := h (-C.Z)
  rw [hp,hq,C.ray_u_at] at h1
  rw [map_neg,C.u_Z,neg_zero,mul_zero] at h0
  apply mul_left_cancel₀ hr.ne'
  linarith only [h1,h0]

theorem ray_peak : C.RayJet peak5 (Rect.D C.a) := by
  let e (i : Fin 5) : Form X := LinearMap.proj (C.π i)
  have hit (i : Fin 5) (x : X) : e i x = x (C.π i) := rfl
  have h0 : e 0 (-C.Z) = 0 := by simp [hit,Z,C.x0]
  have h1 : e 1 (-C.Z) = 0 := by simp [hit,Z,C.x1]
  have h2 : e 2 (-C.Z) = 0 := by simp [hit,Z,C.x2]
  have h3 : e 3 (-C.Z) = 0 := by simp [hit,Z,C.x3]
  have h4 : e 4 (-C.Z) = -1 := by simp [hit,Z,C.x4]
  have ha := (Jet.lin (z := -C.Z) (e 0)).max_eq (Jet.lin (e 1)) (h0.trans h1.symm)
  have hb := (Jet.lin (z := -C.Z) (e 2)).max_eq (Jet.lin (e 3)) (h2.trans h3.symm)
  have hc := ha.max_eq hb (by rw [h0,h1,h2,h3])
  have hd := hc.max_left (Jet.lin (e 4)) (by rw [h4,h0,h1,h2,h3]; norm_num)
  intro y
  have hdir : max (max (e 0 (C.ray y)) (e 1 (C.ray y)))
      (max (e 2 (C.ray y)) (e 3 (C.ray y))) = Rect.D C.a y := by
    rw [C.ray_apply,hit,hit,hit,hit,C.x0,C.x1,C.x2,C.x3,Rect.D]
    simp only [zero_add,sub_eq_add_neg,max_add_add_left,← abs_eq_max_neg]
    rw [add_comm (C.a * y.2.2),add_comm (-(C.a * y.2.2))]
  rw [← hdir,SliceCore.peak_perm C.π (-C.Z)]
  filter_upwards [hd (C.ray y)] with r hr
  rw [SliceCore.peak_perm C.π (-C.Z + r • C.ray y)]
  exact hr

end Slice

namespace Twin.OneInside
variable {m : Twin} {a : ℝ} (h : m.OneInside a)

include h

theorem first_zero {x : X} (hu : m.u.w x = 0) (hv : m.v.w x ≤ 0) :
    m.u.g x = 0 ∧ m.u.minus.g x = 0 := by
  have e := h.u_zero_of_bound h.pos h.lt hu (.inl ⟨rfl,hv⟩)
  exact ⟨e,(m.u.minus_eq x hu).trans e⟩

theorem second_strict {x : X} (hu : m.u.w x = 0) (hv : m.v.w x < 0) :
    (m.v.s = 1 → m.v.g x < 0) ∧ (m.v.s = -1 → m.v.minus.g x < 0) := by
  obtain ⟨g,k,_⟩ := h.end_zero rfl hu hv
  change m.v.g x - m.v.delta x ≤ 0 at k
  rw [PairGate.w_apply] at hv
  constructor <;> intro hs <;> rw [hs] at hv
  · linarith only [k,hv]
  · change m.v.g x - m.v.delta x < 0
    linarith only [g,hv]

theorem d_eval (x : X) : m.D x = -a * m.u.w x := by
  rw [h.d,zero_smul,add_zero,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,neg_mul]

theorem first_bound {x : X} (hv : m.v.w x ≤ 0) :
    a * m.u.w x ≤ m.u.gap x := by
  have d := h.bound x
  rw [zero_mul,add_zero] at d
  linarith only [d,m.v.gap_le_zero hv]

theorem front_plus (hs : m.u.s = 1) {x : X} (hv : m.v.w x ≤ 0) :
    a * m.u.w x ≤ rel (m.u.g x) - rel (m.u.g x - m.u.w x) := by
  have b := h.first_bound hv
  rw [PairGate.gap,Gate.val,Gate.val] at b
  change a * m.u.w x ≤ m.u.s * rel (m.u.g x) - m.u.s * rel (m.u.g x - m.u.delta x) at b
  rw [hs,one_mul,one_mul] at b
  have e : m.u.w x = m.u.delta x := by rw [PairGate.w_apply,hs,one_mul]
  rwa [← e] at b

theorem front_minus (hs : m.u.s = -1) {x : X} (hv : m.v.w x ≤ 0) :
    a * m.u.w x ≤ rel (m.u.minus.g x) - rel (m.u.minus.g x - m.u.w x) := by
  have b := h.first_bound hv
  rw [PairGate.gap,Gate.val,Gate.val] at b
  change a * m.u.w x ≤ m.u.s * rel (m.u.g x) - m.u.s * rel (m.u.minus.g x) at b
  rw [hs,neg_one_mul,neg_one_mul,neg_sub_neg] at b
  have e : m.u.minus.g x - m.u.w x = m.u.g x := by
    change m.u.g x - m.u.delta x - m.u.w x = _
    rw [PairGate.w_apply,hs,neg_one_mul]
    ring
  rwa [e]

theorem front_lower {t g : ℝ} (b : a*t ≤ rel g - rel (g-t)) (ht : 0 < t) : a*t ≤ g := by
  rcases le_total g 0 with hg|hg
  · rw [rel_of_nonpos hg] at b
    exact ((mul_pos h.pos ht).not_ge (by linarith only [b,rel_nonneg (g-t)])).elim
  rw [rel_of_nonneg hg] at b
  linarith only [b,rel_nonneg (g-t)]

theorem front_upper {t g : ℝ} (b : a*t ≤ rel g - rel (g-t)) (ht : t < 0) :
    g ≤ (1-a)*t := by
  rcases le_total g 0 with hg|hg
  · rw [rel_of_nonpos hg] at b
    linarith only [b,le_rel (g-t)]
  rw [rel_of_nonneg hg] at b
  have bad := mul_lt_mul_of_neg_right h.lt ht
  linarith only [b,bad,le_rel (g-t)]

end Twin.OneInside
end MaxFive
end
end

/- RectOneTransfer -/
section
noncomputable section
namespace MaxFive

namespace Slice
variable {u v : Form X} (C : Slice u v)

theorem peak_Z : peak5 C.Z = 1 := by rw [C.Z_eq]; exact peak5_e _
theorem peak_neg_Z : peak5 (-C.Z) = 0 := by norm_num [Z,C.peak_neg_x]

theorem peak_tangent (p q : ℝ) :
    peak5 (C.x 0 0 p q 0) = peak5 (-C.x 0 0 p q 0) := by
  simp only [C.x_neg,neg_zero,C.peak_half _ _ _ 0 le_rfl,abs_neg]

private theorem probe_lt (p q : ℝ) (hn : max |p| |q| = 1) (h : C.α*p + C.β*q < 1) :
    peak5 (C.Z + C.x 0 0 p q 0) < peak5 (-(C.Z + C.x 0 0 p q 0)) + 1 := by
  have e : C.Z + C.x 0 0 p q 0 = C.x 0 0 p q 1 := by rw [Z,← C.x_add]; simp
  rw [e,C.peak_x,C.peak_neg_x]
  simp only [mul_zero,neg_zero,zero_add,hn]
  have lo := le_max_left (1 : ℝ) (-1-C.α*p-C.β*q)
  apply max_lt <;> linarith only [h,lo]

theorem tangent_probes : ∃ w : X, u w = 0 ∧ v w = 0 ∧ peak5 w = peak5 (-w) ∧
    peak5 (C.Z + w) < peak5 (-(C.Z + w)) + 1 ∧
    peak5 (C.Z - w) < peak5 (-(C.Z - w)) + 1 := by
  have pick : ∃ p q : ℝ, max |p| |q| = 1 ∧ |C.α*p + C.β*q| < 1 := by
    rcases lt_or_ge |C.α| 1 with lt|ge
    · exact ⟨1,0,by norm_num,by simpa using lt⟩
    have hb : |C.β| < 1 := by linarith only [C.diamond,ge]
    exact ⟨0,1,by norm_num,by simpa using hb⟩
  obtain ⟨p,q,hn,hq⟩ := pick
  refine ⟨C.x 0 0 p q 0,C.u_x _ _ _ _ _,by simp [C.v_x],C.peak_tangent p q,
    C.probe_lt p q hn (abs_lt.mp hq).2,?_⟩
  rw [sub_eq_add_neg,C.x_neg,neg_zero]
  exact C.probe_lt (-p) (-q) (by simpa using hn) (by linarith only [(abs_lt.mp hq).1])

end Slice

namespace Shallow

theorem symmetric_sum {f : X → ℝ} (hf : Shallow f) (z w : X) :
    f (z+w) + f (z-w) - 2*f z = f (-z+w) + f (-z-w) - 2*f (-z) := by
  obtain ⟨L,hL⟩ := hf.odd
  have a := hL (z+w)
  have b := hL (z-w)
  rw [map_add,neg_add,← sub_eq_add_neg] at a
  rw [map_sub,neg_sub,show w-z = -z+w by abel] at b
  linarith only [a,b,hL z]

end Shallow

namespace Twin.OneInside

variable {m : Twin} {a : ℝ} (h : m.OneInside a) (C : Slice m.u.w m.v.w)

def offset {m : Twin} (C : Slice m.u.w m.v.w) := m.Ap C.Z + m.u.s * rel (m.u.g C.Z)

include h

theorem closed_half {w : X} (hu : m.u.w w = 0) (hv : m.v.w w ≤ 0) : peak5 w = m.Ap w := by
  obtain ⟨y,uy,vy⟩ := h.free 0 (-1)
  apply SliceCore.close_ray m.shAp w y
  intro r hr
  apply h.half_peak h.pos h.lt rfl
  · simp [hu,uy]
  · rw [map_add,map_smul,smul_eq_mul,vy]
    linarith only [hr,hv]

omit h in
theorem offset_lower (sg : m.v.s = -1) : 1 ≤ offset C := by
  have e := m.plus C.Z
  rw [C.peak_Z,Gate.val,Gate.val,sg] at e
  unfold offset
  linarith only [e,rel_nonneg (m.v.g C.Z),m.p_nonneg C.Z]

theorem transfer (sg : m.v.s = -1) (w : X) (uw : m.u.w w = 0) (vw : m.v.w w = 0)
    (sym : peak5 w = peak5 (-w)) :
    peak5 (C.Z+w) = peak5 (-(C.Z+w)) + offset C - rel (m.v.minus.g (C.Z+w)) + m.q (C.Z+w) := by
  have un : m.u.w (-w) = 0 := by simp [uw]
  have vn : m.v.w (-w) = 0 := by simp [vw]
  have ux : m.u.w (C.Z+w) = 0 := by simp [C.u_Z,uw]
  have uo : m.u.w (-(C.Z+w)) = 0 := by rw [map_neg,ux,neg_zero]
  have vo : m.v.w (-(C.Z+w)) ≤ 0 := by
    rw [map_neg,map_add,vw,add_zero]
    exact neg_nonpos.mpr C.v_Z_pos.le
  have uz : m.u.w (-C.Z) = 0 := by simp [C.u_Z]
  have vz : m.v.w (-C.Z) ≤ 0 := by rw [map_neg]; exact neg_nonpos.mpr C.v_Z_pos.le
  have A : m.Ap (C.Z+w) = m.Ap C.Z + peak5 (-(C.Z+w)) := by
    obtain ⟨L,hL⟩ := m.shAp.odd
    have e := hL (C.Z+w)
    rw [map_add,← hL,← hL,← h.closed_half uo vo,← h.closed_half uz vz,C.peak_neg_Z,
      ← h.closed_half uw vw.le,← h.closed_half un vn.le,sym] at e
    linarith only [e]
  have G : m.u.g (C.Z+w) = m.u.g C.Z := by
    obtain ⟨L,hL⟩ := m.u.sh.odd
    have e := hL (C.Z+w)
    rw [map_add,← hL,← hL,(h.first_zero uo vo).1,(h.first_zero uz vz).1,
      (h.first_zero uw vw.le).1,(h.first_zero un vn.le).1] at e
    linarith only [e]
  have Am : m.Am (C.Z+w) = m.Ap (C.Z+w) := by
    have e := m.sub_eq (C.Z+w)
    rw [h.d_eval,ux,mul_zero] at e
    exact (sub_eq_zero.mp e).symm
  rw [m.minus,Am,A,Gate.val,Gate.val,m.u.minus_eq _ ux,G]
  change _ + m.u.s * _ + m.v.s * _ + _ = _
  rw [sg,offset]
  ring

theorem opposite_cap (touch : m.v.g (-C.Z) = 0) (w : X)
    (uw : m.u.w w = 0) (vw : m.v.w w = 0) :
    m.v.minus.g (C.Z+w) + m.v.minus.g (C.Z-w) ≤ 2 * m.v.minus.g C.Z := by
  have a := (h.end_zero rfl (x := -C.Z+w) (by simp [C.u_Z,uw])
    (by rw [map_add,map_neg,vw,add_zero]; exact neg_neg_of_pos C.v_Z_pos)).1
  have b := (h.end_zero rfl (x := -C.Z-w) (by simp [C.u_Z,uw])
    (by rw [map_sub,map_neg,vw,sub_zero]; exact neg_neg_of_pos C.v_Z_pos)).1
  have e := m.v.sh.symmetric_sum C.Z w
  rw [touch] at e
  simp only [PairGate.minus,map_add,map_sub]
  linarith only [a,b,e]

theorem carrier_positive (sg : m.v.s = -1) (touch : m.v.g (-C.Z) = 0) :
    0 < m.v.minus.g C.Z ∧ 0 < -m.N C.Z := by
  have base := offset_lower C sg
  have force (w : X) (uw : m.u.w w = 0) (vw : m.v.w w = 0) (sym : peak5 w = peak5 (-w))
      (lt : peak5 (C.Z + w) < peak5 (-(C.Z + w)) + 1) :
      offset C - 1 < m.v.minus.g (C.Z+w) := by
    have e := h.transfer C sg w uw vw sym
    rcases le_total (m.v.minus.g (C.Z+w)) 0 with hn|hp
    · rw [rel_of_nonpos hn] at e
      linarith only [e,lt,base,m.q_nonneg (C.Z+w)]
    rw [rel_of_nonneg hp] at e
    linarith only [e,lt,m.q_nonneg (C.Z+w)]
  obtain ⟨w,uw,vw,sym,lt,lt'⟩ := C.tangent_probes
  have l := force w uw vw sym lt
  have r := force (-w) (by simp [uw]) (by simp [vw]) (by rw [neg_neg,sym])
    (by simpa only [sub_eq_add_neg] using lt')
  rw [← sub_eq_add_neg] at r
  have hi : offset C - 1 < m.v.minus.g C.Z := by
    linarith only [l,r,h.opposite_cap C touch w uw vw]
  have pos : 0 < m.v.minus.g C.Z := by linarith only [base,hi]
  have e := h.transfer C sg 0 (map_zero _) (map_zero _) (by rw [neg_zero])
  rw [add_zero,C.peak_Z,C.peak_neg_Z,rel_of_nonneg pos.le,q] at e
  refine ⟨pos,?_⟩
  by_contra! hz
  rw [rel_of_nonpos hz] at e
  linarith only [hi,e]

end Twin.OneInside
end MaxFive
end
end

/- RectOneTail -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace Rect

variable {u v : Form X} (C : Slice u v)

/-- A single tail differentiated at the four-way tie. The final carrier
has zero response at the base, so its derivative may be identically zero. -/
structure Tail (R H F : X → ℝ) (s k : ℝ) where
  r : Y → ℝ
  g : Y → ℝ
  z : Y → ℝ
  shR : Shallow r
  shG : Shallow g
  shZ : Shallow z
  jr : C.RayJet R r
  jg : C.RayJet H g
  jz : (∀ y, z y = 0) ∨ C.RayJet F z
  eq : ∀ y, D C.a y = r y + s * rel (g y) + k * rel (z y)
  r0 : ∀ p q, r (p,q,0) = D C.a (p,q,0)
  g0 : ∀ p q, g (p,q,0) = 0
  z0 : ∀ p q, z (p,q,0) ≤ 0

private theorem carrier {F : X → ℝ} (hf : Shallow F)
    (off : ∀ x, u x = 0 → v x < 0 → F x ≤ 0) :
    ∃ z : Y → ℝ, Shallow z ∧ C.RayJet (fun x => rel (F x)) (fun y => rel (z y)) ∧
      ((∀ y, z y = 0) ∨ C.RayJet F z) ∧ ∀ p q, z (p,q,0) ≤ 0 := by
  obtain ⟨d,jd,sd⟩ := hf.jet (-C.Z)
  have le := off (-C.Z) (by rw [map_neg,C.u_Z,neg_zero])
    (by rw [map_neg]; exact neg_neg_of_pos C.v_Z_pos)
  rcases lt_or_eq_of_le le with lt|eq
  · refine ⟨fun _ => 0,Shallow.zero,?_,.inl (fun _ => rfl),fun _ _ => le_rfl⟩
    simpa only [rel,max_self] using C.rayJet_of_jet (jd.rel_of_neg lt)
  refine ⟨_,sd.comp C.ray,C.rayJet_of_jet (jd.rel_of_zero eq),
    .inr (C.rayJet_of_jet jd),fun p q => ?_⟩
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hv,hj⟩ := (pos.and ((C.ray_near (p,q,0)).and (jd (C.ray (p,q,0))))).exists
  have hz := off _ (by rw [C.ray_u_at]; exact mul_zero r) hv
  rw [hj,eq,zero_add] at hz
  exact nonpos_of_mul_nonpos_right hz hr

theorem extract {R H F W : X → ℝ} (s k b : ℝ)
    (hr : Shallow R) (hg : Shallow H) (hf : Shallow F) (hw : Shallow W)
    (stop : W (-C.Z) < 0)
    (off : ∀ x, u x = 0 → v x < 0 → F x ≤ 0)
    (zero : ∀ x, u x = 0 → v x < 0 → H x = 0)
    (source : ∀ x, peak5 x = R x + s * rel (H x) + b * rel (W x) + k * rel (F x)) :
    Nonempty (Tail C R H F s k) := by
  obtain ⟨r,jr,sr⟩ := hr.jet (-C.Z)
  obtain ⟨g,jg,sg⟩ := hg.jet (-C.Z)
  obtain ⟨w,jw,_⟩ := hw.jet (-C.Z)
  obtain ⟨z,sz,jf,choice,z0⟩ := carrier C hf off
  have base := zero (-C.Z) (by rw [map_neg,C.u_Z,neg_zero])
    (by rw [map_neg]; exact neg_neg_of_pos C.v_Z_pos)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have g0 (p q : ℝ) : g (C.ray (p,q,0)) = 0 := by
    obtain ⟨t,ht,hv,hj⟩ := (pos.and ((C.ray_near (p,q,0)).and (jg (C.ray (p,q,0))))).exists
    have hz := zero _ (by rw [C.ray_u_at]; exact mul_zero t) hv
    rw [hj,base,zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left ht.ne'
  have eq (y : Y) : D C.a y = r (C.ray y) + s * rel (g (C.ray y)) + k * rel (z y) := by
    have core := (jr.add ((jg.rel_of_zero base).mul s)).add ((jw.rel_of_neg stop).mul b)
    obtain ⟨t,ht,hpeak,hA,hF⟩ :=
      (pos.and ((C.ray_peak y).and ((core (C.ray y)).and (jf y)))).exists
    dsimp only at hA hF
    rw [source,source,hA,hF] at hpeak
    apply mul_left_cancel₀ ht.ne'
    linarith only [hpeak]
  have r0 (p q : ℝ) : r (C.ray (p,q,0)) = D C.a (p,q,0) := by
    rw [eq,g0,rel_of_nonpos (z0 p q),rel_of_nonpos (le_refl (0:ℝ))]
    ring
  exact ⟨_,_,z,sr.comp C.ray,sg.comp C.ray,sz,C.rayJet_of_jet jr,
    C.rayJet_of_jet jg,choice,eq,r0,g0,z0⟩

end Rect

namespace Twin

abbrev PosTail (m : Twin) (C : Slice m.u.w m.v.w) :=
  Rect.Tail C m.Ap m.u.g (fun x => -m.T x) m.u.s (-1)

abbrev NegTail (m : Twin) (C : Slice m.u.w m.v.w) :=
  Rect.Tail C m.Am m.u.minus.g (fun x => -m.N x) m.u.s 1

namespace OneInside
variable {m : Twin} {a : ℝ} (h : m.OneInside a) (C : Slice m.u.w m.v.w)

include h

theorem posTail (stop : m.v.g (-C.Z) < 0) : Nonempty (m.PosTail C) := by
  refine Rect.extract C m.u.s (-1) m.v.s m.shAp m.u.sh m.shT.neg m.v.sh stop ?_ ?_ ?_
  · intro x hu hv
    have hz := (h.end_zero rfl hu hv).2.2.1
    exact (le_rel _).trans_eq hz
  · exact fun _ hu hv => (h.first_zero hu hv.le).1
  · intro x
    rw [m.plus,Gate.val,Gate.val,p]
    ring

theorem negTail (stop : m.v.minus.g (-C.Z) < 0) : Nonempty (m.NegTail C) := by
  refine Rect.extract C m.u.s 1 m.v.s m.shAm m.u.minus.sh m.shN.neg m.v.minus.sh stop ?_ ?_ ?_
  · intro x hu hv
    have hz := (h.end_zero rfl hu hv).2.2.2
    exact (le_rel _).trans_eq hz
  · exact fun _ hu hv => (h.first_zero hu hv.le).2
  · intro x
    rw [m.minus,Gate.val,Gate.val,q,one_mul]
    rfl

theorem front_sign {G : X → ℝ} {H : Rect.Y → ℝ} (j : C.RayJet G H)
    (base : G (-C.Z) = 0)
    (bound : ∀ x, m.v.w x ≤ 0 →
      a * m.u.w x ≤ rel (G x) - rel (G x - m.u.w x)) :
    (∀ p q : ℝ, 0 < H (p,q,1)) ∧ (∀ p q : ℝ, H (p,q,-1) < 0) := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  constructor
  · intro p q
    obtain ⟨r,hr,hv,hj⟩ := (pos.and ((C.ray_near (p,q,1)).and (j (p,q,1)))).exists
    have b := bound _ hv.le
    rw [C.ray_u_at,hj,base,zero_add,mul_one] at b
    exact pos_of_mul_pos_right ((mul_pos h.pos hr).trans_le (h.front_lower b hr)) hr.le
  · intro p q
    obtain ⟨r,hr,hv,hj⟩ := (pos.and ((C.ray_near (p,q,-1)).and (j (p,q,-1)))).exists
    have b := bound _ hv.le
    rw [C.ray_u_at,hj,base,zero_add,mul_neg_one] at b
    have n := neg_neg_of_pos hr
    have bad := (h.front_upper b n).trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr h.lt) n)
    exact neg_of_mul_neg_right bad hr.le

end OneInside
end Twin
end MaxFive
end
end

/- RectOneBound -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.OneInside

variable {m : Twin} {a : ℝ} (h : m.OneInside a) (C : Slice m.u.w m.v.w)
include h

/-- On opposite tangent displacements the linear part cancels, and the
activation at the positive spare axis contributes a nonpositive remainder. -/
theorem transfer_pair (sg : m.v.s = -1) (touch : m.v.g (-C.Z) = 0)
    (w : X) (uw : m.u.w w = 0) (vw : m.v.w w = 0) (sym : peak5 w = peak5 (-w))
    (hp : 0 ≤ m.v.minus.g (C.Z+w)) (hn : 0 ≤ m.v.minus.g (C.Z-w)) :
    -m.N (-C.Z+w) + -m.N (-C.Z-w) - 2 * -m.N (-C.Z) ≤
      (peak5 (C.Z+w) + peak5 (C.Z-w) - 2*peak5 C.Z) -
      (peak5 (-C.Z+w) + peak5 (-C.Z-w) - 2*peak5 (-C.Z)) := by
  obtain ⟨hk,hn0⟩ := h.carrier_positive C sg touch
  have base := h.transfer C sg 0 (map_zero _) (map_zero _) (by rw [neg_zero])
  rw [add_zero,rel_of_nonneg hk.le,q,rel_of_nonneg hn0.le] at base
  have left := h.transfer C sg w uw vw sym
  have right := h.transfer C sg (-w) (by simp [uw]) (by simp [vw]) (by rw [neg_neg,sym])
  rw [← sub_eq_add_neg,show -(C.Z-w) = -C.Z+w by abel,rel_of_nonneg hn,q] at right
  rw [show -(C.Z+w) = -C.Z-w by abel,rel_of_nonneg hp,q] at left
  have even := m.shN.neg.symmetric_sum C.Z w
  linarith only [base,left,right,even,h.opposite_cap C touch w uw vw,
    le_rel (-m.N (C.Z+w)),le_rel (-m.N (C.Z-w))]

theorem transfer_bound (sg : m.v.s = -1) (touch : m.v.g (-C.Z) = 0)
    {G : Rect.Y → ℝ} (j : C.RayJet (fun x => -m.N x) G) (p q : ℝ) :
    G (p,q,0) + G (-p,-q,0) ≤ -2 * Rect.D C.a (p,q,0) := by
  let y : Rect.Y := (p,q,0)
  let w := C.ray y
  have u0 : m.u.w w = 0 := C.ray_u y
  have v0 : m.v.w w = 0 := by rw [show w = C.ray y from rfl,C.ray_v]; exact zero_mul _
  have ev (r : ℝ) : peak5 (r • w) = peak5 (-(r • w)) := by
    rw [show w = C.x 0 0 (p+q) (p-q) 0 from rfl,← C.x_smul,mul_zero]
    exact C.peak_tangent _ _
  have hd : Rect.D C.a (-y) = Rect.D C.a y := by
    change max (|-p + -q| + C.a * -0) (|-p - -q| - C.a * -0) =
      max (|p+q| + C.a*0) (|p-q| - C.a*0)
    rw [← neg_add,abs_neg,neg_sub_neg,abs_sub_comm q p,neg_zero]
  have hi : Jet peak5 C.Z (fun x => x (C.π 4)) := by rw [C.Z_eq]; exact Jet.peak5_e _
  obtain ⟨d,hj,_⟩ := m.v.minus.sh.jet C.Z
  have hk := (h.carrier_positive C sg touch).1
  have close (x : X) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < m.v.minus.g (C.Z + r • x) :=
    (hj.tendsto x).eventually_const_lt hk
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have pack (t : Rect.Y) := (close (C.ray t)).and
    ((hi (C.ray t)).and ((C.ray_peak t).and (j t)))
  obtain ⟨r,hr,⟨hp,mp,np,gp⟩,hn,mn,nn,gn⟩ := (pos.and ((pack y).and (pack (-y)))).exists
  simp only [map_neg,smul_neg,← sub_eq_add_neg,Pi.neg_apply,hd] at hn mn nn gn
  have hpair := h.transfer_pair C sg touch (r • w) (by simp [u0]) (by simp [v0]) (ev r)
    hp.le hn.le
  have goal : G y + G (-y) ≤ -2 * Rect.D C.a y := by
    apply le_of_mul_le_mul_left _ hr
    dsimp only [w] at hpair
    dsimp only at mp mn gp gn
    linarith only [hpair,mp,mn,np,nn,gp,gn]
  simpa [y] using goal

theorem neg_bound (sg : m.v.s = -1) (touch : m.v.g (-C.Z) = 0) (M : m.NegTail C) :
    Rect.Bound C.a M.z :=
  M.jz.imp_right fun j => h.transfer_bound C sg touch j

end MaxFive.Twin.OneInside
end
end

/- RectOne -/
section
noncomputable section
namespace MaxFive.Twin.OneInside

variable {m : Twin} {a : ℝ} (h : m.OneInside a) (C : Slice m.u.w m.v.w)

theorem mixed_neg (su : m.u.s = -1) (M : m.PosTail C) : Nonempty (Rect.Mixed C.a (-1)) := by
  refine ⟨M.r,M.g,M.z,M.shR,M.shG,M.shZ,fun y => ?_,M.r0,M.g0,M.z0⟩
  simp only [M.eq,su]

theorem mixed_pos (su : m.u.s = 1) (M : m.NegTail C) (b : Rect.Bound C.a M.z) :
    ∃ S : Rect.Mixed C.a 1, Rect.Bound C.a S.Z := by
  have eq (x : Rect.Y) : Rect.D C.a x =
      M.r x + 1 * rel (M.g x) + 1 * rel (M.z x) := by simp only [M.eq,su]
  exact ⟨⟨M.r,M.g,M.z,M.shR,M.shG,M.shZ,eq,M.r0,M.g0,M.z0⟩,b⟩

include h

theorem same_pos (su : m.u.s = 1) (M : m.PosTail C) : Nonempty (Rect.Same C.a 1) := by
  have hu : m.u.w (-C.Z) = 0 := by rw [map_neg,C.u_Z,neg_zero]
  have hv : m.v.w (-C.Z) ≤ 0 := by rw [map_neg]; exact neg_nonpos.mpr C.v_Z_pos.le
  obtain ⟨hp,hn⟩ := h.front_sign C M.jg (h.first_zero hu hv).1 (fun _ e => h.front_plus su e)
  refine ⟨M.r,M.g,M.z,M.shR,M.shG,M.shZ,fun x => ?_,M.r0,M.g0,M.z0,hp,hn⟩
  simp only [M.eq,su]
  ring

theorem same_neg (su : m.u.s = -1) (M : m.NegTail C)
    (choice : Nonempty (m.PosTail C) ∨ Rect.Bound C.a M.z) :
    ∃ S : Rect.Same C.a (-1), Nonempty (Rect.Aux C.a a S) ∨ Rect.Bound C.a S.Z := by
  have hu : m.u.w (-C.Z) = 0 := by rw [map_neg,C.u_Z,neg_zero]
  have hv : m.v.w (-C.Z) ≤ 0 := by rw [map_neg]; exact neg_nonpos.mpr C.v_Z_pos.le
  obtain ⟨hp,hn⟩ := h.front_sign C M.jg (h.first_zero hu hv).2 (fun _ e => h.front_minus su e)
  have eq (x : Rect.Y) : Rect.D C.a x =
      M.r x + (-1) * rel (M.g x) - (-1) * rel (M.z x) := by
    simp only [M.eq,su]
    ring
  let S : Rect.Same C.a (-1) :=
    ⟨M.r,M.g,M.z,M.shR,M.shG,M.shZ,eq,M.r0,M.g0,M.z0,hp,hn⟩
  refine ⟨S,?_⟩
  rcases choice with available|bound
  · obtain ⟨P⟩ := available
    have er := C.rayJet_sub P.jr M.jr (-a) (fun x => (m.sub_eq x).trans (h.d_eval x))
    have eg := C.rayJet_sub P.jg M.jg (-1) (fun x => by
      change m.u.g x - (m.u.g x - m.u.delta x) = -1 * m.u.w x
      rw [m.u.w_apply,su]
      ring)
    refine .inl ⟨P.z,P.shZ,P.z0,fun x => ?_⟩
    change Rect.D C.a x = M.r x - a * x.2.2 - rel (M.g x - x.2.2) - rel (P.z x)
    simp only [P.eq,er,eg,su,neg_one_mul,← sub_eq_add_neg]
    ring
  · exact .inr bound

/-- Four sign configurations. When the second gate touches zero, transfer
the strict positive-axis constraint to the negative-axis carrier. -/
theorem models :
    Nonempty (Rect.Same C.a 1) ∨
    (∃ S : Rect.Same C.a (-1), Nonempty (Rect.Aux C.a a S) ∨ Rect.Bound C.a S.Z) ∨
    Nonempty (Rect.Mixed C.a (-1)) ∨
    ∃ M : Rect.Mixed C.a 1, Rect.Bound C.a M.Z := by
  have hu : m.u.w (-C.Z) = 0 := by rw [map_neg,C.u_Z,neg_zero]
  have hv : m.v.w (-C.Z) < 0 := by rw [map_neg]; exact neg_neg_of_pos C.v_Z_pos
  have strict := h.second_strict hu hv
  rcases m.v.sign with sv|sv
  · obtain ⟨P⟩ := h.posTail C (strict.1 sv)
    rcases m.u.sign with su|su
    · exact .inl (h.same_pos C su P)
    · exact .inr (.inr (.inl (mixed_neg C su P)))
  · obtain ⟨M⟩ := h.negTail C (strict.2 sv)
    rcases lt_or_eq_of_le (h.end_zero rfl hu hv).1 with stop|touch
    · obtain ⟨P⟩ := h.posTail C stop
      rcases m.u.sign with su|su
      · exact .inl (h.same_pos C su P)
      · exact .inr (.inl (h.same_neg C su M (.inl ⟨P⟩)))
    · have bound := h.neg_bound C sv touch M
      rcases m.u.sign with su|su
      · exact .inr (.inr (.inr (mixed_pos C su M bound)))
      · exact .inr (.inl (h.same_neg C su M (.inr bound)))

end MaxFive.Twin.OneInside
end
end

/- RectSameJet -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Rect

def e : Y := (0,0,1)

def height : Form Y where
  toFun x := x.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def W : Submodule ℝ Y := LinearMap.ker height

theorem memW {x : Y} : x ∈ W ↔ x.2.2 = 0 := Iff.rfl

def Along (f : Y → ℝ) (z w : Y) (d : ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, f (z + r • w) = f z + r*d

structure Spike (f : Y → ℝ) (z : Y) (p n : ℝ) : Prop where
  pos : Along f z e p
  neg : Along f z (-e) n

structure TwinSpike (f : Y → ℝ) (z : Y) (c b d : ℝ) : Prop where
  pos : Spike f z (c+b+d) (c-b-d)
  neg : Spike f (-z) (c+b-d) (c-b+d)

variable {f g : Y → ℝ} {z w : Y} {p n q m c b d : ℝ}

namespace Along

theorem unique (hf : Along f z w p) (hg : Along f z w q) : p = q := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, h₁, h₂⟩ := (hp.and (Filter.Eventually.and hf hg)).exists
  exact mul_left_cancel₀ ht.ne' (add_left_cancel (h₁.symm.trans h₂))

theorem add (hf : Along f z w p) (hg : Along g z w q) :
    Along (fun x => f x + g x) z w (p+q) := by
  filter_upwards [hf, hg] with t h₁ h₂
  rw [h₁, h₂, mul_add]
  abel

theorem sub (hf : Along f z w p) (hg : Along g z w q) :
    Along (fun x => f x - g x) z w (p-q) := by
  filter_upwards [hf, hg] with t h₁ h₂
  rw [h₁, h₂, mul_sub]
  abel

theorem mul (hf : Along f z w p) (a : ℝ) :
    Along (fun x => a * f x) z w (a*p) := by
  filter_upwards [hf] with t h
  rw [h, mul_add, mul_left_comm a t]

theorem tendsto (hf : Along f z w p) :
    Tendsto (fun r : ℝ => f (z + r • w)) (𝓝[>] 0) (𝓝 (f z)) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (tendsto_const_nhds (x := f z)).add (ht.mul_const p)
  exact (show Tendsto (fun r : ℝ => f z + r*p) (𝓝[>] 0) (𝓝 (f z)) from
    by simpa using hh).congr' (Filter.EventuallyEq.symm hf)

theorem rel_of_neg (hf : Along f z w p) (h : f z < 0) :
    Along (fun x => rel (f x)) z w 0 := by
  filter_upwards [hf.tendsto.eventually (gt_mem_nhds h)] with t ht
  simp only [rel_of_nonpos (show f (z + t • w) < 0 from ht).le,
    rel_of_nonpos h.le, mul_zero, add_zero]

theorem rel_of_zero (hf : Along f z w p) (h : f z = 0) :
    Along (fun x => rel (f x)) z w (rel p) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hf, hp] with t ht h₀
  rw [ht,h,zero_add,rel_of_nonpos (le_refl 0),zero_add,rel_abs,rel_abs,abs_mul,
    abs_of_pos h₀]
  ring

end Along

namespace Spike

theorem unique (hf : Spike f z p n) (hg : Spike f z q m) : p = q ∧ n = m :=
  ⟨hf.pos.unique hg.pos, hf.neg.unique hg.neg⟩

theorem add (hf : Spike f z p n) (hg : Spike g z q m) :
    Spike (fun x => f x + g x) z (p+q) (n+m) :=
  ⟨hf.pos.add hg.pos, hf.neg.add hg.neg⟩

theorem sub (hf : Spike f z p n) (hg : Spike g z q m) :
    Spike (fun x => f x - g x) z (p-q) (n-m) :=
  ⟨hf.pos.sub hg.pos, hf.neg.sub hg.neg⟩

theorem mul (hf : Spike f z p n) (a : ℝ) :
    Spike (fun x => a * f x) z (a*p) (a*n) :=
  ⟨hf.pos.mul a, hf.neg.mul a⟩

theorem rel_of_neg (hf : Spike f z p n) (h : f z < 0) :
    Spike (fun x => rel (f x)) z 0 0 :=
  ⟨hf.pos.rel_of_neg h, hf.neg.rel_of_neg h⟩

theorem rel_of_zero (hf : Spike f z p n) (h : f z = 0) :
    Spike (fun x => rel (f x)) z (rel p) (rel n) :=
  ⟨hf.pos.rel_of_zero h, hf.neg.rel_of_zero h⟩

end Spike

theorem spikes (hf : Shallow f) :
    ∃ (c b : ℝ) (S : Finset (Form Y)),
    (∀ z, GeneralPoint W S z → ∃ d, TwinSpike f z c b d) ∧
    ((∀ z, z ∈ W → f z = f (-z)) → ∀ z, f z - f (-z) = 2*b*z.2.2) := by
  obtain ⟨K,P,S,hc,hg⟩ := hf.generic_pair W
  refine ⟨K e,P e,S,?_,?_⟩
  · intro x hx
    obtain ⟨Q,hq⟩ := hg x hx
    refine ⟨Q e,⟨hq.pos e,?_⟩,⟨hq.neg e,?_⟩⟩
    · simpa only [Along,hc.even,map_neg,sub_eq_add_neg] using hq.pos (-e)
    · simpa only [Along,hc.even,map_neg,sub_eq_add_neg,neg_neg] using hq.neg (-e)
  · intro he x
    have hw : x - x.2.2 • e ∈ W := by simp [memW,e]
    have hz := hc.odd (x - x.2.2 • e)
    rw [he _ hw,map_sub,map_smul,smul_eq_mul] at hz
    rw [hc.odd]
    linarith

theorem D_zero (a : ℝ) (hz : z ∈ W) : D a z = D a (-z) := by
  have h := memW.mp hz
  simp only [D, Prod.fst_neg, Prod.snd_neg, h, neg_zero, mul_zero, add_zero, sub_zero,
    show -z.1 + -z.2.1 = -(z.1 + z.2.1) from by ring,
    show -z.1 - -z.2.1 = -(z.1 - z.2.1) from by ring, abs_neg]

theorem spikeD {a : ℝ} (hz : z ∈ W)
    (h : (|z.1 - z.2.1| < |z.1 + z.2.1| ∧ p = a) ∨
         (|z.1 + z.2.1| < |z.1 - z.2.1| ∧ p = -a)) :
    Spike (D a) z p (-p) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp := (tendsto_const_nhds (x := |z.1 + z.2.1|)).add (ht.const_mul a)
  have hn := (tendsto_const_nhds (x := |z.1 - z.2.1|)).sub (ht.const_mul a)
  have hp' := (tendsto_const_nhds (x := |z.1 + z.2.1|)).add (ht.neg.const_mul a)
  have hn' := (tendsto_const_nhds (x := |z.1 - z.2.1|)).sub (ht.neg.const_mul a)
  have ht0 := memW.mp hz
  rcases h with ⟨h,he⟩ | ⟨h,he⟩ <;> rw [he]
  · constructor
    · filter_upwards [hn.eventually_lt hp (by simpa using h)] with t hu
      simp only [D,e,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        ht0,mul_zero,add_zero,mul_one,zero_add,sub_zero,max_eq_left h.le,
        max_eq_left (show |z.1 - z.2.1| - a*t < |z.1 + z.2.1| + a*t from hu).le]
      ring
    · filter_upwards [hn'.eventually_lt hp' (by simpa using h)] with t hu
      simp only [D,e,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ht0,neg_zero,mul_zero,add_zero,(show t * (-1) = -t by ring),
        zero_add,sub_zero,max_eq_left h.le,
        max_eq_left (show |z.1 - z.2.1| - a*(-t) < |z.1 + z.2.1| + a*(-t) from hu).le]
      ring
  · constructor
    · filter_upwards [hp.eventually_lt hn (by simpa using h)] with t hu
      simp only [D,e,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        ht0,mul_zero,add_zero,mul_one,zero_add,sub_zero,max_eq_right h.le,
        max_eq_right (show |z.1 + z.2.1| + a*t < |z.1 - z.2.1| - a*t from hu).le]
      ring
    · filter_upwards [hp'.eventually_lt hn' (by simpa using h)] with t hu
      simp only [D,e,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ht0,neg_zero,mul_zero,add_zero,(show t * (-1) = -t by ring),
        zero_add,sub_zero,max_eq_right h.le,
        max_eq_right (show |z.1 + z.2.1| + a*(-t) < |z.1 - z.2.1| - a*(-t) from hu).le]
      ring

theorem regularSpot (a : ℝ) (S : Finset (Form Y)) (p : ℝ) (hp : p = a ∨ p = -a) :
    ∃ z, GeneralPoint W S z ∧ Spike (D a) z p (-p) ∧ Spike (D a) (-z) p (-p) := by
  have hc : Continuous (fun x : Y => |x.1+x.2.1|) :=
    (continuous_fst.add (continuous_fst.comp continuous_snd)).abs
  have hd : Continuous (fun x : Y => |x.1-x.2.1|) :=
    (continuous_fst.sub (continuous_fst.comp continuous_snd)).abs
  have ex : ∃ z, GeneralPoint W S z ∧
      ((|z.1-z.2.1| < |z.1+z.2.1| ∧ p = a) ∨ (|z.1+z.2.1| < |z.1-z.2.1| ∧ p = -a)) := by
    rcases hp with hp | hp
    · obtain ⟨x,hx,hg⟩ := GeneralPoint.exists_in S (show ((1,1,0) : Y) ∈ W from rfl)
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt hd hc).mem_nhds (by dsimp; norm_num)))
      exact ⟨x,hg,Or.inl ⟨hx,hp⟩⟩
    · obtain ⟨x,hx,hg⟩ := GeneralPoint.exists_in S (show ((1,-1,0) : Y) ∈ W from rfl)
        (mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc hd).mem_nhds (by dsimp; norm_num)))
      exact ⟨x,hg,Or.inr ⟨hx,hp⟩⟩
  obtain ⟨x,hg,hs⟩ := ex
  refine ⟨x,hg,spikeD hg.mem hs,spikeD hg.neg.mem ?_⟩
  simpa only [Prod.fst_neg, Prod.snd_neg,
    show -x.1 + -x.2.1 = -(x.1 + x.2.1) from by ring,
    show -x.1 - -x.2.1 = -(x.1 - x.2.1) from by ring, abs_neg] using hs

end MaxFive.Rect
end
end

/- RectSameSpot -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Rect

def cut (z u : ℝ) := if z = 0 then rel u else 0

lemma cut_nn (z u : ℝ) : 0 ≤ cut z u := by
  by_cases h : z = 0
  · simpa [cut,h] using rel_nonneg u
  · simp [cut,h]

lemma cut_off {z : ℝ} (hz : z < 0) (u : ℝ) : cut z u = 0 := by simp [cut,hz.ne]

lemma Spike.cut {f : Y → ℝ} {z : Y} {p n : ℝ} (hf : Spike f z p n) (hz : f z ≤ 0) :
    Spike (fun x => rel (f x)) z (cut (f z) p) (cut (f z) n) := by
  rcases hz.eq_or_lt with h | h
  · simpa [Rect.cut,h] using hf.rel_of_zero h
  · simpa [cut_off h] using hf.rel_of_neg h

def axisX : Form Y where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def axisV : Form Y where
  toFun x := x.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Frame (R H Z : Y → ℝ) where
  c : ℝ
  b : ℝ
  k : ℝ
  l : ℝ
  g : ℝ
  j : ℝ
  S : Finset (Form Y)
  xy : ∀ z, GeneralPoint W S z → z.1 ≠ 0 ∧ z.2.1 ≠ 0
  get : ∀ z, GeneralPoint W S z →
    ∃ r h q, TwinSpike R z c b r ∧ TwinSpike H z k l h ∧ TwinSpike Z z g j q

structure Sample {R H Z : Y → ℝ} (F : Frame R H Z) (a m : ℝ) where
  z : Y
  mem : z ∈ W
  nz : z.1 ≠ 0
  dp : Spike (D a) z m (-m)
  dn : Spike (D a) (-z) m (-m)
  r : ℝ
  h : ℝ
  q : ℝ
  rr : TwinSpike R z F.c F.b r
  hh : TwinSpike H z F.k F.l h
  zz : TwinSpike Z z F.g F.j q

variable {R H Z : Y → ℝ} {a m : ℝ}

theorem frame_exists (hr : Shallow R) (hh : Shallow H) (hz : Shallow Z) :
    Nonempty (Frame R H Z) := by
  classical
  obtain ⟨c,b,S,hs,_⟩ := spikes hr
  obtain ⟨k,l,T,ht,_⟩ := spikes hh
  obtain ⟨g,j,U,hu,_⟩ := spikes hz
  refine ⟨c,b,k,l,g,j, (S ∪ (T ∪ U)) ∪ {axisX,axisV}, ?_, ?_⟩
  · intro x hx
    constructor
    · intro h
      have he := hx.regular axisX (by simp) h (1,0,0) rfl
      exact one_ne_zero he
    · intro h
      have he := hx.regular axisV (by simp) h (0,1,0) rfl
      exact one_ne_zero he
  · intro x hx
    have hy := hx.mono subset_union_left
    obtain ⟨r,hr'⟩ := hs x (hy.mono subset_union_left)
    obtain ⟨h,hh'⟩ := ht x ((hy.mono subset_union_right).mono subset_union_left)
    obtain ⟨q,hz'⟩ := hu x ((hy.mono subset_union_right).mono subset_union_right)
    exact ⟨r,h,q,hr',hh',hz'⟩

theorem Frame.pick (F : Frame R H Z) (hm : m = a ∨ m = -a) :
    Nonempty (Sample F a m) := by
  obtain ⟨z,hz,hd,hn⟩ := regularSpot a F.S m hm
  obtain ⟨r,h,q,hr,hh,hq⟩ := F.get z hz
  exact ⟨z,hz.mem,(F.xy z hz).1,hd,hn,r,h,q,hr,hh,hq⟩

theorem Frame.inside (F : Frame R H Z) (a : ℝ) {w : Y} (hw : w ∈ W)
    {U : Set Y} (hu : IsOpen U) (hu' : w ∈ U) :
    ∃ m, (m = a ∨ m = -a) ∧ ∃ B : Sample F a m, B.z ∈ U := by
  obtain ⟨z,hz,hg⟩ := GeneralPoint.exists_in F.S hw
    (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hu'))
  obtain ⟨r,h,q,hr,hh,hq⟩ := F.get z hg
  obtain ⟨hx,hy⟩ := F.xy z hg
  have ne : |z.1-z.2.1| ≠ |z.1+z.2.1| := by
    intro he
    rcases abs_eq_abs.mp he with h | h
    · exact hy (by linarith)
    · exact hx (by linarith)
  have ex : ∃ m, (m = a ∨ m = -a) ∧
      ((|z.1-z.2.1| < |z.1+z.2.1| ∧ m = a) ∨ (|z.1+z.2.1| < |z.1-z.2.1| ∧ m = -a)) := by
    rcases ne.lt_or_gt with h | h
    · exact ⟨a,Or.inl rfl,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨-a,Or.inr rfl,Or.inr ⟨h,rfl⟩⟩
  obtain ⟨m,hm,he⟩ := ex
  refine ⟨m,hm,⟨z,hg.mem,hx,spikeD hg.mem he,spikeD hg.neg.mem ?_,r,h,q,hr,hh,hq⟩,hz⟩
  simpa only [Prod.fst_neg, Prod.snd_neg,
    show -z.1 + -z.2.1 = -(z.1 + z.2.1) from by ring,
    show -z.1 - -z.2.1 = -(z.1 - z.2.1) from by ring, abs_neg] using he

lemma D_base_pos (a : ℝ) {x : Y} (hx : x ∈ W) (hn : x.1 ≠ 0 ∨ x.2.1 ≠ 0) :
    0 < D a x := by
  simp only [D,memW.mp hx,mul_zero,add_zero,sub_zero]
  by_contra! h
  have h₁ := (abs_nonneg (x.1+x.2.1)).antisymm (le_trans (le_max_left _ _) h)
  have h₂ := (abs_nonneg (x.1-x.2.1)).antisymm (le_trans (le_max_right _ _) h)
  have he := abs_eq_zero.mp h₁.symm
  have hf := abs_eq_zero.mp h₂.symm
  rcases hn with hn | hn <;> exact hn (by linarith)

lemma Bound.strict (h : Bound a Z) (hn : ¬∀ x, Z x = 0) {x : Y}
    (hx : x ∈ W) (hxy : x.1 ≠ 0 ∨ x.2.1 ≠ 0) : Z x + Z (-x) < 0 := by
  have hp := D_base_pos a hx hxy
  have he := (h.resolve_left hn) x.1 x.2.1
  have hi : (x.1,x.2.1,(0 : ℝ)) = x := by rw [← memW.mp hx]
  have hj : (-x.1,-x.2.1,(0 : ℝ)) = -x := by
    simpa using congrArg Neg.neg hi
  rw [hi,hj] at he
  linarith

theorem Frame.quiet (F : Frame R H Z) (hz : Shallow Z) (hb : Bound a Z) :
    ∃ m, (m = a ∨ m = -a) ∧ ∃ B : Sample F a m,
      Spike (fun x => rel (Z x)) B.z 0 0 ∧ Spike (fun x => rel (Z x)) (-B.z) 0 0 := by
  by_cases hall : ∀ x, Z x = 0
  · obtain ⟨B⟩ := F.pick (a := a) (m := a) (Or.inl rfl)
    refine ⟨a,Or.inl rfl,B,?_,?_⟩ <;> constructor <;>
      simp only [Along,hall,rel_of_nonpos (le_refl (0 : ℝ)),mul_zero,add_zero,
        eventually_true]
  obtain ⟨L,hl⟩ := hz.odd
  have ex : ∃ z, z ∈ W ∧ (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ L z = 0 := by
    let u : Y := (1,0,0)
    let v : Y := (0,1,0)
    by_cases hu : L u = 0
    · exact ⟨u,rfl,Or.inl one_ne_zero,hu⟩
    · refine ⟨L u • v - L v • u, ?_, Or.inr ?_, ?_⟩
      · simp [memW,u,v]
      · simpa [u,v] using hu
      · simp [mul_comm]
  obtain ⟨z,hz',hxy,he⟩ := ex
  have hh := hl z
  have hi := hb.strict hall hz' hxy
  have hu : IsOpen {x : Y | Z x < 0 ∧ Z (-x) < 0} :=
    (isOpen_lt hz.cont continuous_const).inter
      (isOpen_lt (hz.cont.comp continuous_neg) continuous_const)
  obtain ⟨m,hm,B,hB⟩ := F.inside a hz' hu (show Z z < 0 ∧ Z (-z) < 0 from
    ⟨by linarith,by linarith⟩)
  exact ⟨m,hm,B,B.zz.pos.rel_of_neg hB.1,B.zz.neg.rel_of_neg hB.2⟩

end MaxFive.Rect
end
end

/- RectSameStart -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.Same

variable {a s m : ℝ} (S : Same a s)

lemma h_zero {z : Y} (hz : z ∈ W) : S.H z = 0 := by
  simpa [← memW.mp hz] using S.h0 z.1 z.2.1

lemma z_le {z : Y} (hz : z ∈ W) : S.Z z ≤ 0 := by
  simpa [← memW.mp hz] using S.z0 z.1 z.2.1

lemma h_pos {z : Y} (h : 0 < z.2.2) : 0 < S.H z := by
  have he : z.2.2 • (z.1 / z.2.2, z.2.1 / z.2.2, (1 : ℝ)) = z := by
    ext <;> simp [mul_div_cancel₀ _ h.ne']
  exact (mul_pos h (S.hp _ _)).trans_eq ((S.shH.hom h.le _).symm.trans (congrArg S.H he))

lemma h_neg {z : Y} (h : z.2.2 < 0) : S.H z < 0 := by
  have hp := neg_pos.mpr h
  have he : (-z.2.2) • (z.1 / (-z.2.2), z.2.1 / (-z.2.2), (-1 : ℝ)) = z := by
    ext
    · exact mul_div_cancel₀ _ hp.ne'
    · exact mul_div_cancel₀ _ hp.ne'
    · simp
  exact ((congrArg S.H he).symm.trans (S.shH.hom hp.le _)).trans_lt
    (mul_neg_of_pos_of_neg hp (S.hn _ _))

lemma h_spike {z : Y} {p n : ℝ} (hz : z ∈ W) (hh : Spike S.H z p n) :
    Spike (fun x => rel (S.H x)) z p 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have he := S.h_zero hz
  constructor
  · filter_upwards [hh.pos,hp] with t ht h
    rw [rel_of_nonneg (S.h_pos (z:=z+t • e) (by simpa [e,memW.mp hz] using h)).le,ht,he]
    simp [rel]
  · filter_upwards [hp] with t h
    rw [rel_of_nonpos (S.h_neg (z:=z+t • (-e)) (by simpa [e,memW.mp hz] using h)).le,he]
    simp [rel]

private lemma sums {F : Frame S.R S.H S.Z} (B : Sample F a m) {u v w x : ℝ}
    (hp : Spike (fun y => rel (S.Z y)) B.z u v)
    (hn : Spike (fun y => rel (S.Z y)) (-B.z) w x) :
    2*m = 2*(F.c+F.b) + 2*s*(F.k+F.l) - s*(u+w) ∧
    -2*m = 2*(F.c-F.b) - s*(v+x) := by
  have he := funext S.eq
  have h₁ := B.dp
  have h₂ := B.dn
  rw [he] at h₁ h₂
  obtain ⟨j,k⟩ := h₁.unique ((B.rr.pos.add ((S.h_spike B.mem B.hh.pos).mul s)).sub (hp.mul s))
  obtain ⟨r,t⟩ := h₂.unique
    ((B.rr.neg.add ((S.h_spike (W.neg_mem B.mem) B.hh.neg).mul s)).sub (hn.mul s))
  exact ⟨by linarith only [j,r],by linarith only [k,t]⟩

private lemma compare {F : Frame S.R S.H S.Z} {n : ℝ}
    (B : Sample F a m) (C : Sample F a n) {u v w x i j k l : ℝ}
    (hp : Spike (fun y => rel (S.Z y)) B.z u v)
    (hn : Spike (fun y => rel (S.Z y)) (-B.z) w x)
    (gp : Spike (fun y => rel (S.Z y)) C.z i j)
    (gn : Spike (fun y => rel (S.Z y)) (-C.z) k l)
    (h : u+w ≤ i+k) (g : v+x ≤ j+l) : m = n := by
  obtain ⟨h₁,h₂⟩ := S.sums B hp hn
  obtain ⟨h₃,h₄⟩ := S.sums C gp gn
  rcases le_total 0 s with hs | hs
  · linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h hs,mul_le_mul_of_nonneg_left g hs]
  · linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonpos_left h hs,mul_le_mul_of_nonpos_left g hs]

private lemma no_quiet (ha : 0 < a) {F : Frame S.R S.H S.Z} (B : Sample F a m)
    (hp : Spike (fun y => rel (S.Z y)) B.z 0 0)
    (hn : Spike (fun y => rel (S.Z y)) (-B.z) 0 0) : False := by
  have eq {n : ℝ} (C : Sample F a n) : m = n := by
    apply S.compare B C hp hn (C.zz.pos.cut (S.z_le C.mem))
      (C.zz.neg.cut (S.z_le (W.neg_mem C.mem)))
    · exact add_le_add (cut_nn _ _) (cut_nn _ _)
    · exact add_le_add (cut_nn _ _) (cut_nn _ _)
  obtain ⟨P⟩ := F.pick (a:=a) (m:=a) (Or.inl rfl)
  obtain ⟨N⟩ := F.pick (a:=a) (m:=-a) (Or.inr rfl)
  linarith only [ha,eq P,eq N]

theorem bound_impossible (ha : 0 < a) (hb : Bound a S.Z) : False := by
  obtain ⟨F⟩ := frame_exists S.shR S.shH S.shZ
  obtain ⟨_,_,B,hp,hn⟩ := F.quiet S.shZ hb
  exact S.no_quiet ha B hp hn

private lemma slope_mono {u v : ℝ} (x : ℝ) (h : |u| ≤ |v|) :
    rel (x+u) + rel (x-u) ≤ rel (x+v) + rel (x-v) := by
  rw [rel_even,rel_even]
  exact add_le_add le_rfl (max_le_max le_rfl h)

theorem odd_tangent (ha : 0 < a) : ¬∀ z, z ∈ W → S.Z z = S.Z (-z) := by
  intro he
  obtain ⟨F⟩ := frame_exists S.shR S.shH S.shZ
  have hz {m : ℝ} (B : Sample F a m) : S.Z B.z = 0 ∧ S.Z (-B.z) = 0 := by
    have eq := he _ B.mem
    rcases (S.z_le B.mem).eq_or_lt with h | h
    · exact ⟨h,eq.symm.trans h⟩
    · exact (S.no_quiet ha B (B.zz.pos.rel_of_neg h)
        (B.zz.neg.rel_of_neg (eq ▸ h))).elim
  have eq {m n : ℝ} (B : Sample F a m) (C : Sample F a n) (h : |B.q| ≤ |C.q|) :
      m = n := by
    apply S.compare B C (B.zz.pos.rel_of_zero (hz B).1) (B.zz.neg.rel_of_zero (hz B).2)
      (C.zz.pos.rel_of_zero (hz C).1) (C.zz.neg.rel_of_zero (hz C).2)
    · exact slope_mono _ h
    · rw [add_comm (rel _), add_comm (rel (F.g-F.j-C.q))]
      exact slope_mono _ h
  obtain ⟨P⟩ := F.pick (a:=a) (m:=a) (Or.inl rfl)
  obtain ⟨N⟩ := F.pick (a:=a) (m:=-a) (Or.inr rfl)
  rcases le_total |P.q| |N.q| with h | h
  · linarith only [ha,eq P N h]
  · linarith only [ha,eq N P h]

end MaxFive.Rect.Same
end
end

/- RectSameTurns -/
section
noncomputable section
namespace MaxFive.Rect

structure Turn where
  L : Y →ₗ[ℝ] Y
  t : ∀ z, (L z).2.2 = z.2.2
  keep : ∀ (a : ℝ) z, D a (L z) = D a z

namespace Turn

def id : Turn := ⟨LinearMap.id,fun _ => rfl,fun _ _ => rfl⟩

def flip : Turn where
  L := {
    toFun := fun x => (-x.1,-x.2.1,x.2.2)
    map_add' := by intro x y; simp [add_comm]
    map_smul' := by intro r x; simp }
  t _ := rfl
  keep a x := by
    change D a (-x.1,-x.2.1,x.2.2) = D a x
    simp only [D,show -x.1 + -x.2.1 = -(x.1+x.2.1) from by ring,
      show -x.1 - -x.2.1 = -(x.1-x.2.1) from by ring,abs_neg]

def swap : Turn where
  L := {
    toFun := fun x => (x.2.1,x.1,x.2.2)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  t _ := rfl
  keep a x := by
    change D a (x.2.1,x.1,x.2.2) = D a x
    simp only [D,add_comm x.2.1 x.1,abs_sub_comm x.2.1 x.1]

def comp (T U : Turn) : Turn where
  L := T.L.comp U.L
  t x := (T.t _).trans (U.t x)
  keep a x := (T.keep a _).trans (U.keep a x)

end Turn

variable {a s θ : ℝ}

namespace Same

def reorient (S : Same a s) (T : Turn) : Same a s where
  R := fun x => S.R (T.L x)
  H := fun x => S.H (T.L x)
  Z := fun x => S.Z (T.L x)
  shR := S.shR.comp T.L
  shH := S.shH.comp T.L
  shZ := S.shZ.comp T.L
  eq x := (T.keep a x).symm.trans (S.eq (T.L x))
  r0 u v := by
    let y := T.L (u,v,0)
    have he : y.2.2 = 0 := T.t _
    have h : S.R y = D a y := by simpa [← he] using S.r0 y.1 y.2.1
    exact h.trans (T.keep _ _)
  h0 u v := S.h_zero (T.t _)
  z0 u v := S.z_le (T.t _)
  hp u v := S.h_pos ((show (0:ℝ) < (1:ℝ) from zero_lt_one).trans_eq (T.t (u,v,1)).symm)
  hn u v := S.h_neg ((T.t (u,v,-1)).trans_lt (show (-1:ℝ) < 0 from neg_one_lt_zero))

def East (S : Same a s) : Prop := S.Z (-1,0,0) < S.Z (1,0,0)

theorem orient (S : Same a s) (ha : 0 < a) : ∃ T : Turn, (S.reorient T).East := by
  rcases lt_trichotomy (S.Z (-1,0,0)) (S.Z (1,0,0)) with h | h | h
  · exact ⟨Turn.id,h⟩
  · rcases lt_trichotomy (S.Z (0,-1,0)) (S.Z (0,1,0)) with g | g | g
    · exact ⟨Turn.swap,g⟩
    · exfalso
      apply S.odd_tangent ha
      obtain ⟨L,hL⟩ := S.shZ.odd
      have h₁ : L (1,0,0) = 0 := by simpa [h] using (hL (1,0,0)).symm
      have h₂ : L (0,1,0) = 0 := by simpa [g] using (hL (0,1,0)).symm
      intro z hz
      have he : z = z.1 • ((1,0,0) : Y) + z.2.1 • ((0,1,0) : Y) := by
        ext <;> simp [memW.mp hz]
      apply sub_eq_zero.mp
      rw [hL,he,map_add,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,add_zero]
    · refine ⟨Turn.swap.comp Turn.flip,?_⟩
      change S.Z (-0,-(-1),0) < S.Z (-0,-1,0)
      simpa using g
  · refine ⟨Turn.flip,?_⟩
    change S.Z (-(-1),-0,0) < S.Z (-1,-0,0)
    simpa using h

theorem east_line (S : Same a s) (he : S.East) :
    ∃ k b c : ℝ, 0 < k ∧ ∀ u v t, S.Z (u,v,t) - S.Z (-u,-v,-t) = k*(u-c*v)+b*t := by
  obtain ⟨L,hL⟩ := S.shZ.odd
  have hk : 0 < L (1,0,0) := by
    have h := hL (1,0,0)
    simp at h
    unfold East at he
    linarith
  refine ⟨L (1,0,0),L e,-L (0,1,0)/L (1,0,0),hk,?_⟩
  intro u v t
  change S.Z (u,v,t) - S.Z (-(u,v,t)) = _
  have h : ((u,v,t) : Y) = u • ((1,0,0) : Y) + v • ((0,1,0) : Y) + t • e := by
    ext <;> simp [e]
  rw [hL,h,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  field_simp
  ring

end Same

def Aux.reorient {S : Same a (-1)} (B : Aux a θ S) (T : Turn) :
    Aux a θ (S.reorient T) where
  P := fun x => B.P (T.L x)
  shP := B.shP.comp T.L
  p0 u v := by
    let y := T.L (u,v,0)
    have he : y.2.2 = 0 := T.t _
    change B.P y ≤ 0
    simpa [← he] using B.p0 y.1 y.2.1
  eq x := by
    have h := B.eq (T.L x)
    rw [T.keep,T.t] at h
    exact h

end MaxFive.Rect
end
end

/- RectSameLine -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect

private theorem vanishing_side {f : Y → ℝ} (hf : Shallow f) {U : Set Y} (hu : IsOpen U)
    {z v : Y} (hz : z ∈ W) (hv : v ∈ W) (hline : ∀ r : ℝ, z + r • v ∈ U)
    (hfv : f v = 0) (s : ℝ) (hs : 0 < s*s)
    (zero : ∀ x ∈ U, 0 < s*x.2.2 → f x = 0) (x : Y) (r : ℝ) :
    f (x + r • v) = f x := by
  have hl : ∀ l : Form Y, l v ≠ 0 → ∃ y : Y, l y = 0 ∧
      ∃ p : Form Y, ∀ᶠ t in 𝓝 y, f t = p t := by
    intro l hl
    let w := z + (-l z/l v) • v
    let q := s • e + (-l (s • e)/l v) • v
    have hw : l w = 0 := by
      simp only [w,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hl,add_neg_cancel]
    have hq : l q = 0 := by
      unfold q
      have e₁ : ∀ r : ℝ, l (r • v) = r*l v := fun r => by rw [map_smul,smul_eq_mul]
      rw [map_add,e₁,div_mul_cancel₀ _ hl,add_neg_cancel]
    have hw' : w.2.2 = 0 := memW.mp (W.add_mem hz (W.smul_mem _ hv))
    have hq' : q.2.2 = s := by simp [q,e,memW.mp hv]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hy : Tendsto (fun t : ℝ => w + t • q) (𝓝[>] 0) (𝓝 w) := by
      simpa using (tendsto_const_nhds (x:=w)).add (ht.smul (tendsto_const_nhds (x:=q)))
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t,ht',htU⟩ := (hp.and (hy.eventually (hu.mem_nhds (hline _)))).exists
    have he : 0 < s*(w + t • q).2.2 := by
      simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,hw',hq',zero_add]
      rw [mul_left_comm]
      exact mul_pos ht' hs
    have ho : IsOpen {y : Y | 0 < s*y.2.2} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp continuous_snd))
    refine ⟨w+t • q,by rw [map_add,hw,map_smul,hq,smul_zero,add_zero],0,?_⟩
    filter_upwards [hu.eventually_mem htU,ho.eventually_mem he] with y h₁ h₂
    exact zero y h₁ h₂
  simpa [hfv] using hf.affine_along_of_local v hl x r

def sheet (a d : ℝ) (x : Y) :=
  |x.1+d*a*x.2.2| + |x.2.1-a*x.2.2| + d*a*x.2.2

theorem sheet_sh (a d : ℝ) : Shallow (sheet a d) := by
  exact ((Shallow.ridge (axisX + (d*a) • height)).add
    (Shallow.ridge (axisV - a • height))).add (Shallow.lin ((d*a) • height))

private theorem left_sheet {u v t : ℝ} (h : u < -|t|) :
    max (|u+v|+t) (|u-v|-t) = -u+|v-t| := by
  have ht := le_abs_self t
  have hn := neg_le_abs t
  have hp := le_abs_self (v-t)
  have hm := neg_le_abs (v-t)
  apply le_antisymm
  · apply max_le
    · apply (le_sub_iff_add_le).mp
      rw [abs_le]
      constructor <;> linarith
    · apply (sub_le_iff_le_add).mpr
      rw [abs_le]
      constructor <;> linarith
  · have hp' := le_max_left (|u+v|+t) (|u-v|-t)
    have hn' := le_max_right (|u+v|+t) (|u-v|-t)
    rcases le_total 0 (v-t) with h' | h'
    · rw [abs_of_nonneg h']
      linarith only [hn',neg_le_abs (u-v)]
    · rw [abs_of_nonpos h']
      linarith only [hp',neg_le_abs (u+v)]

theorem sheet_eq (a d : ℝ) (hd : d = 1 ∨ d = -1) (x : Y)
    (hx : x.1 < -|a*x.2.2| ∨ |a*x.2.2| < d*x.2.1) :
    D a x = sheet a d x := by
  unfold D sheet
  rcases hx with h | h
  · rw [left_sheet h,abs_of_neg (show x.1+d*a*x.2.2 < 0 from by
      rcases hd with hd | hd <;> rw [hd] <;>
        linarith only [h,le_abs_self (a*x.2.2),neg_le_abs (a*x.2.2)])]
    ring
  rcases hd with hd | hd
  · rw [hd,one_mul] at h ⊢
    have hu := left_sheet (v:=-x.1) (show -x.2.1 < -|a*x.2.2| by linarith)
    rw [show -x.2.1 + -x.1 = -(x.1+x.2.1) by ring,abs_neg,
        show -x.2.1 - -x.1 = x.1-x.2.1 by ring,neg_neg,
        show -x.1 - a*x.2.2 = -(x.1+a*x.2.2) by ring,abs_neg] at hu
    rw [hu,abs_of_pos (show 0 < x.2.1-a*x.2.2 by linarith [le_abs_self (a*x.2.2)])]
    ring
  · rw [hd,neg_one_mul] at h ⊢
    have hu := left_sheet (v:=x.1) (show x.2.1 < -|a*x.2.2| by linarith)
    rw [add_comm x.2.1,abs_sub_comm x.2.1] at hu
    rw [hu,neg_mul,← sub_eq_add_neg,abs_of_neg (show x.2.1-a*x.2.2 < 0 by
      linarith [neg_le_abs (a*x.2.2)])]
    ring

namespace Same

variable {a s : ℝ} (S : Same a s)

theorem drift {k b c : ℝ} (hk : 0 < k)
    (hl : ∀ u v t, S.Z (u,v,t) - S.Z (-u,-v,-t) = k*(u-c*v)+b*t) :
    ∃ d, (d = 1 ∨ d = -1) ∧
      ∀ (x : Y) (r : ℝ), let y := x+r • ((c,1,0) : Y)
        S.R y - sheet a d y = S.R x - sheet a d x ∧
        S.R y + s*S.H y - sheet a d y = S.R x + s*S.H x - sheet a d x := by
  obtain ⟨d,hd,hc⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ r : ℝ, 0 ≤ -1+r*c → 0 < d*r := by
    rcases le_total 0 c with h | h
    · refine ⟨1,Or.inl rfl,fun r hr => ?_⟩
      rw [one_mul]
      by_contra! h'
      linarith [mul_nonpos_of_nonpos_of_nonneg h' h]
    · refine ⟨-1,Or.inr rfl,fun r hr => ?_⟩
      rw [neg_one_mul]
      by_contra! h'
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) h]
  let U := {x : Y | S.Z x < 0 ∧ (x.1 < -|a*x.2.2| ∨ |a*x.2.2| < d*x.2.1)}
  have ht : Continuous (fun x : Y => |a*x.2.2|) :=
    (continuous_const.mul (continuous_snd.comp continuous_snd)).abs
  have hu : IsOpen U := (isOpen_lt S.shZ.cont continuous_const).inter
    ((isOpen_lt continuous_fst ht.neg).union
      (isOpen_lt ht (continuous_const.mul (continuous_fst.comp continuous_snd))))
  let z : Y := (-1,0,0)
  let v : Y := (c,1,0)
  have line : ∀ r : ℝ, z + r • v ∈ U := by
    intro r
    change S.Z _ < 0 ∧ _
    simp only [z,v,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,
      zero_add,add_zero,abs_zero,neg_zero]
    constructor
    · have h := hl (-1+r*c) r 0
      rw [neg_zero] at h
      have e := S.z0 (-(-1+r*c)) (-r)
      linarith only [h,e,hk]
    · exact (lt_or_ge (-1+r*c) 0).imp_right (hc r)
  have hr : S.R v = sheet a d v := by
    rw [show S.R v = D a v from S.r0 c 1]
    simp [D,sheet,v]
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h,abs_of_nonneg (show 0 ≤ c+1 by linarith),max_eq_left]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_nonpos h,abs_of_nonpos (show c-1 ≤ 0 by linarith),max_eq_right]
      · ring
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : S.H v = 0 := S.h0 c 1
  refine ⟨d,hd,fun x r => ⟨?_,?_⟩⟩
  · apply vanishing_side (S.shR.sub (sheet_sh a d)) hu (show z ∈ W from rfl)
      (show v ∈ W from rfl) line (sub_eq_zero.mpr hr) (-1) (by norm_num) _ x r
    intro y hy ht
    have eq := S.eq y
    rw [rel_of_nonpos (S.h_neg (z:=y) (by linarith only [ht])).le,
      rel_of_nonpos hy.1.le, sheet_eq a d hd y hy.2] at eq
    exact sub_eq_zero.mpr (by linarith only [eq])
  · apply vanishing_side ((S.shR.add (S.shH.mul s)).sub (sheet_sh a d)) hu
      (show z ∈ W from rfl) (show v ∈ W from rfl) line
      (show S.R v + s*S.H v - sheet a d v = 0 by rw [hv,hr]; ring) 1 (by norm_num) _ x r
    intro y hy ht
    have eq := S.eq y
    rw [rel_of_nonneg (S.h_pos (z:=y) (by linarith only [ht])).le,
      rel_of_nonpos hy.1.le, sheet_eq a d hd y hy.2] at eq
    exact sub_eq_zero.mpr (by linarith only [eq])

end Same
end MaxFive.Rect
end
end

/- RectSameAxis -/
section
noncomputable section
namespace MaxFive.Rect

lemma sheet_neg (a d : ℝ) (x : Y) :
    sheet a d (-x) = sheet a d x - 2*d*a*x.2.2 := by
  simp only [sheet, Prod.fst_neg,Prod.snd_neg,
    show -x.1 + d*a*(-x.2.2) = -(x.1+d*a*x.2.2) from by ring,
    show -x.2.1 - a*(-x.2.2) = -(x.2.1-a*x.2.2) from by ring,abs_neg]
  ring

theorem zero_cross {a u v : ℝ} (ha : 0 < a)
    (he : D a (u,v,1) = D a (-u,-v,-1)) : u = 0 ∨ v = 0 := by
  simp only [D,mul_one,mul_neg,show -u + -v = -(u+v) from by ring,
    show -u - -v = -(u-v) from by ring,abs_neg] at he
  have h : |u+v| = |u-v| := by
    rcases lt_trichotomy |u+v| |u-v| with h | h | h
    · have h₁ := le_max_right (|u+v| + -a) (|u-v| - -a)
      rw [← he] at h₁
      rcases le_max_iff.mp h₁ with h₁ | h₁ <;> linarith
    · exact h
    · have h₁ := le_max_left (|u+v| + a) (|u-v| - a)
      rw [he] at h₁
      rcases le_max_iff.mp h₁ with h₁ | h₁ <;> linarith
  rcases abs_eq_abs.mp h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

namespace Same

variable {a s : ℝ} (S : Same a s)

private theorem flat_diff (u v : ℝ) (hz : S.Z (u,v,1) = S.Z (-u,-v,-1)) :
    D a (u,v,1) - D a (-u,-v,-1) = S.R (u,v,1) + s*S.H (u,v,1) - S.R (-u,-v,-1) := by
  rw [S.eq (u,v,1), S.eq (-u,-v,-1), rel_of_nonneg (S.hp u v).le,
    rel_of_nonpos (S.hn (-u) (-v)).le, hz]
  ring

structure Axial where
  k : ℝ
  kp : 0 < k
  odd : ∀ u v, S.Z (u,v,1) - S.Z (-u,-v,-1) = k*u
  Rline : ∀ u v t, S.R (u,v,t) - |v-a*t| = S.R (u,0,t) - |0-a*t|
  Hline : ∀ u v t, S.H (u,v,t) = S.H (u,0,t)

theorem axial (ha : 0 < a) (hs : s ≠ 0) (he : S.East) : Nonempty S.Axial := by
  obtain ⟨k,b,c,hk,hl⟩ := S.east_line he
  obtain ⟨d,_,h⟩ := S.drift hk hl
  let u := -b/k
  have hu : k*u = -b := by unfold u; rw [mul_div_cancel₀ _ hk.ne']
  have hz (r : ℝ) : S.Z (u+r*c,r,1) = S.Z (-(u+r*c),-r,-1) := by
    apply sub_eq_zero.mp
    rw [hl]
    linarith only [hu]
  have h0 : S.Z (u,0,1) = S.Z (-u,0,-1) := by simpa using hz 0
  have de : D a (u,0,1) = D a (-u,0,-1) := by
    simp only [D,add_zero,sub_zero,abs_neg,mul_one,mul_neg,
      sub_neg_eq_add, ← sub_eq_add_neg]
    exact max_comm _ _
  let x : Y := (u,0,1)
  let w : Y := (c,1,0)
  have test (r : ℝ) (hr : r ≠ 0) : u+r*c = 0 := by
    have hp := (h x r).2
    have hn := (h (-x) (-r)).1
    change S.R (-x+(-r) • w) - sheet a d (-x+(-r) • w) = _ at hn
    rw [neg_smul,← neg_add,sheet_neg,sheet_neg] at hn
    have eq : x+r • w = (u+r*c,r,1) := by simp [x,w]
    have eq' : -(x+r • w) = (-(u+r*c),-r,-1) := by simp [eq]
    change S.R (x+r • w) + s*S.H (x+r • w) - sheet a d (x+r • w) = _ at hp
    rw [eq] at hp
    rw [eq',eq] at hn
    have hx : -x = (-u,0,-1) := by simp [x]
    rw [hx] at hn
    change S.R _ - (sheet a d _ - 2*d*a*1) =
      S.R (-u,0,-1) - (sheet a d (u,0,1) - 2*d*a*1) at hn
    unfold x at hp
    have hc := S.flat_diff _ _ (hz r)
    have h₀ := S.flat_diff _ _ h0
    rw [neg_zero] at h₀
    exact (zero_cross ha (by linarith only [hp,hn,hc,h₀,de] :
      D a (u+r*c,r,1) = D a (-(u+r*c),-r,-1))).resolve_right hr
  have h₁ := test 1 one_ne_zero
  have h₂ := test (-1) (by norm_num)
  have hc : c = 0 := by linarith only [h₁,h₂]
  have hb : b = 0 := by
    have : u = 0 := by linarith only [h₁,h₂]
    rw [this,mul_zero] at hu
    linarith only [hu]
  subst c
  subst b
  have hline (p q t : ℝ) :
      S.R (p,q,t) - |q-a*t| = S.R (p,0,t) - |0-a*t| ∧
      S.H (p,q,t) = S.H (p,0,t) := by
    have hy := h (p,0,t) q
    simp only [sheet,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_zero,add_zero,mul_one,zero_add] at hy
    have he : ((p,0,t) : Y) + q • ((0,1,0) : Y) = (p,q,t) := by simp
    rw [he] at hy
    constructor
    · linarith only [hy.1]
    · exact mul_left_cancel₀ hs (by linarith only [hy.1,hy.2])
  exact ⟨k,hk,fun p q => by simpa using hl p q 1,
    fun p q t => (hline p q t).1,fun p q t => (hline p q t).2⟩

end Same
end MaxFive.Rect
end
end

/- RectSame -/
section
noncomputable section
namespace MaxFive.Rect.Same

variable {a θ : ℝ}

private lemma values (ha : 0 < a) (v : ℝ) (hv : 0 ≤ v) (hu : v ≤ a) :
    D a (a/2,v,1) - |v-a*1| = a/2+2*v ∧
    D a (-(a/2),-v,-1) - |-v-a*(-1)| = |a/2-v|+v := by
  have h₁ : |a/2-v| - a ≤ |a/2+v| + a := by
    apply sub_le_iff_le_add.mpr
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (a/2+v)]
  have h₂ : |a/2+v| + -a ≤ |a/2-v| - -a := by
    rw [abs_of_nonneg (show 0 ≤ a/2+v by linarith)]
    linarith [abs_nonneg (a/2-v)]
  simp only [D,mul_neg,mul_one,show -(a/2) + -v = -(a/2+v) from by ring,
    show -(a/2) - -v = -(a/2-v) from by ring,abs_neg]
  rw [max_eq_left h₁,max_eq_right h₂,abs_of_nonneg (show 0 ≤ a/2+v by linarith),
    abs_of_nonpos (show v-a ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ -v - -a by linarith)]
  constructor <;> ring

private def Profile (a : ℝ) (P : Y → ℝ) : Prop :=
  ∃ u w : ℝ, ∀ v, 0 ≤ v → v ≤ a →
    rel (P (a/2,v,1)) + (a/2+2*v) = u ∧
    rel (P (-(a/2),-v,-1)) + (|a/2-v|+v) = w

private theorem no_profile {P : Y → ℝ} (ha : 0 < a)
    (hp : Shallow P) (h : Profile a P) : False := by
  obtain ⟨u,w,he⟩ := h
  obtain ⟨hu,hw⟩ := he a ha.le le_rfl
  rw [abs_of_nonpos (show a/2-a ≤ 0 by linarith)] at hw
  have h₁ : a/2+2*a ≤ u := by linarith only [hu,rel_nonneg (P (a/2,a,1))]
  have h₂ : a/2+a ≤ w := by linarith only [hw,rel_nonneg (P (-(a/2),-a,-1))]
  obtain ⟨L,hL⟩ := hp.odd
  have mid (v : ℝ) (hv : 0 ≤ v) (hl : v < a) :
      L (a/2,v,1) = u-w-(a/2+2*v)+(|a/2-v|+v) := by
    obtain ⟨p,q⟩ := he v hv hl.le
    have h₃ : 0 < rel (P (a/2,v,1)) := by linarith only [p,h₁,hl]
    have h₄ : 0 < rel (P (-(a/2),-v,-1)) := by
      rcases le_total 0 (a/2-v) with h | h
      · rw [abs_of_nonneg h] at q
        linarith only [q,h₂,ha]
      · rw [abs_of_nonpos h] at q
        linarith only [q,h₂,hl]
    have pos (r : ℝ) (hr : 0 < rel r) : rel r = r := by
      rcases le_total 0 r with hh | hh
      · exact rel_of_nonneg hh
      · exact (hr.ne (rel_of_nonpos hh).symm).elim
    rw [pos _ h₃] at p
    rw [pos _ h₄] at q
    have h₅ := hL (a/2,v,1)
    change P (a/2,v,1) - P (-(a/2),-v,-1) = _ at h₅
    linarith only [p,q,h₅]
  have p := mid (a/4) (by linarith) (by linarith)
  have q := mid (a/2) (by linarith) (by linarith)
  have r := mid (3*a/4) (by linarith) (by linarith)
  rw [abs_of_nonneg (show 0 ≤ a/2-a/4 by linarith)] at p
  rw [abs_of_nonneg (show 0 ≤ a/2-a/2 by linarith)] at q
  rw [abs_of_nonpos (show a/2-3*a/4 ≤ 0 by linarith)] at r
  have line : ((a/2,a/4,1) : Y) + (a/2,3*a/4,1) = ((a/2,a/2,1) : Y) + (a/2,a/2,1) := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add]
    ring
  have eq := congrArg L line
  rw [map_add,map_add] at eq
  linarith only [p,q,r,eq,ha]

private lemma pos_profile (S : Same a 1) (ha : 0 < a) (A : S.Axial) : Profile a S.Z := by
  refine ⟨S.R (a/2,0,1)-|0-a*1|+S.H (a/2,0,1),
    S.R (-(a/2),0,-1)-|0-a*(-1)|,fun v hv hl => ?_⟩
  have p := S.eq (a/2,v,1)
  have n := S.eq (-(a/2),-v,-1)
  rw [rel_of_nonneg (S.hp _ _).le, A.Hline] at p
  rw [rel_of_nonpos (S.hn _ _).le] at n
  obtain ⟨h₁,h₂⟩ := values ha v hv hl
  exact ⟨by linarith only [p,h₁,A.Rline (a/2) v 1],
    by linarith only [n,h₂,A.Rline (-(a/2)) (-v) (-1)]⟩

private lemma aux_profile (S : Same a (-1)) (ha : 0 < a) (A : S.Axial)
    (B : Aux a θ S) : Profile a B.P := by
  refine ⟨S.R (a/2,0,1)-|0-a*1|-θ*1-rel (S.H (a/2,0,1)-1),
    S.R (-(a/2),0,-1)-|0-a*(-1)|-θ*(-1)-rel (S.H (-(a/2),0,-1)-(-1)),
    fun v hv hl => ?_⟩
  have p := B.eq (a/2,v,1)
  have n := B.eq (-(a/2),-v,-1)
  rw [A.Hline] at p n
  obtain ⟨h₁,h₂⟩ := values ha v hv hl
  exact ⟨by linarith only [p,h₁,A.Rline (a/2) v 1],
    by linarith only [n,h₂,A.Rline (-(a/2)) (-v) (-1)]⟩

theorem pos_impossible (S : Same a 1) (ha : 0 < a) : False := by
  obtain ⟨T,hT⟩ := S.orient ha
  obtain ⟨A⟩ := (S.reorient T).axial ha one_ne_zero hT
  exact no_profile ha (S.reorient T).shZ ((S.reorient T).pos_profile ha A)

theorem neg_impossible (S : Same a (-1)) (ha : 0 < a)
    (h : Nonempty (Aux a θ S) ∨ Bound a S.Z) : False := by
  rcases h with hh | hb
  · obtain ⟨B⟩ := hh
    obtain ⟨T,hT⟩ := S.orient ha
    obtain ⟨A⟩ := (S.reorient T).axial ha (by norm_num) hT
    exact no_profile ha (B.reorient T).shP ((S.reorient T).aux_profile ha A (B.reorient T))
  · exact S.bound_impossible ha hb

end MaxFive.Rect.Same
end
end

/- RectMixed -/
section
noncomputable section
namespace MaxFive.Rect.Mixed

variable {a m : ℝ}

private theorem pair_eq (M : Mixed a 1) {F : Frame M.R M.H M.Z}
    (B : Sample F a m) {u v w x : ℝ}
    (hp : Spike (fun y => rel (M.Z y)) B.z u v)
    (hn : Spike (fun y => rel (M.Z y)) (-B.z) w x) :
    (m = F.c+F.b+B.r+rel (F.k+F.l+B.h)+u) ∧
    (-m = F.c-F.b-B.r+rel (F.k-F.l-B.h)+v) ∧
    (m = F.c+F.b-B.r+rel (F.k+F.l-B.h)+w) ∧
    (-m = F.c-F.b+B.r+rel (F.k-F.l+B.h)+x) := by
  have eq : D a = fun y => M.R y + rel (M.H y) + rel (M.Z y) := by
    funext y
    simpa using M.eq y
  have hh (z : Y) (hz : z ∈ W) : M.H z = 0 := by
    simpa [← memW.mp hz] using M.h0 z.1 z.2.1
  have h₁ := B.dp
  have h₂ := B.dn
  rw [eq] at h₁ h₂
  obtain ⟨s,t⟩ := h₁.unique ((B.rr.pos.add (B.hh.pos.rel_of_zero (hh _ B.mem))).add hp)
  obtain ⟨p,q⟩ := h₂.unique ((B.rr.neg.add (B.hh.neg.rel_of_zero (hh _ (W.neg_mem B.mem)))).add hn)
  exact ⟨s,t,p,q⟩

private lemma choose_rel (x : ℝ) : rel x = 0 ∨ rel x = x := by
  rcases le_total x 0 with h | h
  · exact Or.inl (rel_of_nonpos h)
  · exact Or.inr (rel_of_nonneg h)

private lemma alternate {c b k l h r : ℝ} (hc : c < 0) (hk : c+k < 0)
    (hp : m = c+b+r+rel (k+l+h)) (hn : -m = c-b-r+rel (k-l-h)) :
    (m = c+b+r ∧ -m = c-b-r+k-l-h) ∨
    (m = c+b+r+k+l+h ∧ -m = c-b-r) := by
  rcases choose_rel (k+l+h) with a | a <;> rcases choose_rel (k-l-h) with d | d
  · exfalso
    linarith only [hp,hn,a,d,hc]
  · left
    constructor <;> linarith only [hp,hn,a,d]
  · right
    constructor <;> linarith only [hp,hn,a,d]
  · exfalso
    linarith only [hp,hn,a,d,hk]

private lemma quiet_slope {c b k l h r : ℝ} (ha : 0 < a) (hm : m = a ∨ m = -a)
    (bp : c+b ≤ -a) (bn : c-b ≤ -a) (kp : c+b+k+l ≤ -a) (kn : c-b+k-l ≤ -a)
    (hp : m = c+b+r+rel (k+l+h)+0) (hn : -m = c-b-r+rel (k-l-h)+0)
    (gp : m = c+b-r+rel (k+l-h)+0) (gn : -m = c-b+r+rel (k-l+h)+0) :
    b = m ∧ l = 0 := by
  have hc : c < 0 := by linarith only [ha,bp,bn]
  have hk : c+k < 0 := by linarith only [ha,kp,kn]
  rw [add_zero] at hp hn gp gn
  have h₁ := alternate hc hk hp hn
  have h₂ := alternate (m:=m) (h:=-h) (r:=-r) (l:=l) (b:=b) hc hk
    (by simpa [sub_eq_add_neg] using gp) (by simpa [sub_eq_add_neg] using gn)
  rcases h₁ with ⟨s,t⟩ | ⟨s,t⟩ <;> rcases h₂ with ⟨p,q⟩ | ⟨p,q⟩
  · exfalso
    rcases hm with hm | hm <;> linarith only [hm,s,t,p,q,ha,bp,kn]
  · constructor <;> linarith only [s,t,p,q]
  · constructor <;> linarith only [s,t,p,q]
  · exfalso
    rcases hm with hm | hm <;> linarith only [hm,s,t,p,q,ha,bn,kp]

private lemma bounds (M : Mixed a 1) {F : Frame M.R M.H M.Z} (B : Sample F a m) :
    F.c+F.b ≤ m ∧ F.c-F.b ≤ -m ∧ F.c+F.b+F.k+F.l ≤ m ∧ F.c-F.b+F.k-F.l ≤ -m := by
  have hz (z : Y) (h : z ∈ W) : M.Z z ≤ 0 := by
    simpa [← memW.mp h] using M.z0 z.1 z.2.1
  obtain ⟨p,n,q,r⟩ := M.pair_eq B (B.zz.pos.cut (hz _ B.mem))
    (B.zz.neg.cut (hz _ (W.neg_mem B.mem)))
  have u := cut_nn (M.Z B.z) (F.g+F.j+B.q)
  have v := cut_nn (M.Z B.z) (F.g-F.j-B.q)
  have w := cut_nn (M.Z (-B.z)) (F.g+F.j-B.q)
  have x := cut_nn (M.Z (-B.z)) (F.g-F.j+B.q)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [p,q,u,w,rel_nonneg (F.k+F.l+B.h),rel_nonneg (F.k+F.l-B.h)]
  · linarith only [n,r,v,x,rel_nonneg (F.k-F.l-B.h),rel_nonneg (F.k-F.l+B.h)]
  · linarith only [p,q,u,w,le_rel (F.k+F.l+B.h),le_rel (F.k+F.l-B.h)]
  · linarith only [n,r,v,x,le_rel (F.k-F.l-B.h),le_rel (F.k-F.l+B.h)]

private lemma slope_even (M : Mixed a 1) {F : Frame M.R M.H M.Z} (B : Sample F a m)
    (hl : F.l = 0) (hb : Bound a M.Z) : F.b = m := by
  have hz (z : Y) (h : z ∈ W) : M.Z z ≤ 0 := by
    simpa [← memW.mp h] using M.z0 z.1 z.2.1
  have hp := B.zz.pos.cut (hz _ B.mem)
  have hn := B.zz.neg.cut (hz _ (W.neg_mem B.mem))
  have off : (Spike (fun x => rel (M.Z x)) B.z 0 0) ∨
      (Spike (fun x => rel (M.Z x)) (-B.z) 0 0) := by
    by_cases hall : ∀ x, M.Z x = 0
    · left
      constructor <;> simp [Along,hall,rel]
    have h := hb.strict hall B.mem (Or.inl B.nz)
    rcases lt_or_ge (M.Z B.z) 0 with h₁ | h₁
    · exact Or.inl (B.zz.pos.rel_of_neg h₁)
    · exact Or.inr (B.zz.neg.rel_of_neg (by linarith only [h,h₁]))
  rcases off with hh | hh
  · obtain ⟨p,n,q,r⟩ := M.pair_eq B hh hn
    simp only [hl,add_zero,sub_zero] at p n q r
    linarith only [p,n,q,r,cut_nn (M.Z (-B.z)) (F.g+F.j-B.q),
      cut_nn (M.Z (-B.z)) (F.g-F.j+B.q)]
  · obtain ⟨p,n,q,r⟩ := M.pair_eq B hp hh
    simp only [hl,add_zero,sub_zero] at p n q r
    linarith only [p,n,q,r,cut_nn (M.Z B.z) (F.g+F.j+B.q),
      cut_nn (M.Z B.z) (F.g-F.j-B.q)]

theorem pos_impossible (M : Mixed a 1) (ha : 0 < a) (h : Bound a M.Z) : False := by
  obtain ⟨F⟩ := frame_exists M.shR M.shH M.shZ
  obtain ⟨P⟩ := F.pick (a:=a) (m:=a) (Or.inl rfl)
  obtain ⟨N⟩ := F.pick (a:=a) (m:=-a) (Or.inr rfl)
  obtain ⟨_,bn,_,kn⟩ := M.bounds P
  obtain ⟨bp,_,kp,_⟩ := M.bounds N
  obtain ⟨m,hm,B,hp,hn⟩ := F.quiet M.shZ h
  obtain ⟨p,n,q,r⟩ := M.pair_eq B hp hn
  obtain ⟨_,hl⟩ := quiet_slope ha hm bp bn kp kn p n q r
  linarith only [ha,M.slope_even P hl h,M.slope_even N hl h]

end MaxFive.Rect.Mixed
end
end

/- RectSameCases -/
section
noncomputable section
namespace MaxFive.Twin.OneInside

theorem remaining {m : Twin} {a : ℝ} (h : m.OneInside a) (C : Slice m.u.w m.v.w) :
    Nonempty (Rect.Mixed C.a (-1)) := by
  rcases h.models C with hp | hn | hm | hm
  · obtain ⟨S⟩ := hp
    exact (S.pos_impossible C.a_pos).elim
  · obtain ⟨S,hs⟩ := hn
    exact (S.neg_impossible C.a_pos hs).elim
  · exact hm
  · obtain ⟨M,hb⟩ := hm
    exact (M.pos_impossible C.a_pos hb).elim

end MaxFive.Twin.OneInside
end
end

/- RectNegativeAlgebra -/
section
noncomputable section

namespace MaxFive.Rect.Neg

/-- Sum on opposite rays on one side of the zero-height plane. -/
def total (p x : ℝ) := rel (p+x) + rel (p-x)

/-- Imbalance of the two height increments between the opposite rays. -/
def imbalance (p n x : ℝ) := rel (p+x) + rel (n-x) - (rel (p-x) + rel (n+x))

private theorem imbalance_psi (p n x : ℝ) :
    imbalance p n x = psi p x - psi n x := by
  unfold imbalance
  linarith only [rel_odd p x, rel_odd n x]

theorem total_mono (p : ℝ) {x y : ℝ} (h : |x| ≤ |y|) : total p x ≤ total p y := by
  rw [total,total,rel_even,rel_even]
  exact add_le_add_right (max_le_max (le_refl _) h) _

private theorem psi_mono {p n x : ℝ} (h : p ≤ n) (hx : 0 ≤ x) :
    psi p x ≤ psi n x := by
  rw [psi_pos_clip hx, psi_pos_clip hx]
  exact max_le_max (le_refl _) (min_le_min h (le_refl _))

private theorem psi_rest (p x : ℝ) :
    p - psi p x = rel (p-x) - rel (-p-x) := by
  have he := rel_sub_neg (p+x)
  rw [neg_add,← sub_eq_add_neg] at he
  linarith only [he,rel_odd p x]

private theorem psi_rest_mono {p n : ℝ} (h : p ≤ n) (x : ℝ) :
    p - psi p x ≤ n - psi n x := by
  rw [psi_rest,psi_rest]
  exact sub_le_sub (max_le_max (le_refl _) (by linarith only [h]))
    (max_le_max (le_refl _) (by linarith only [h]))

private theorem clip_twice {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (p : ℝ) :
    psi (psi p y) x = psi p x := by
  have hy : 0 ≤ y := hx.trans h
  rcases le_total p (-y) with hl | hl
  · rw [psi_of_le hy hl, psi_of_le hx (neg_le_neg h), psi_of_le hx (hl.trans (neg_le_neg h))]
  rcases le_total y p with hu | hu
  · rw [psi_of_ge hy hu, psi_of_ge hx h, psi_of_ge hx (h.trans hu)]
  rw [psi_of_abs_le (abs_le.mpr ⟨hl,hu⟩)]

private theorem gap_mono {p n x y : ℝ} (hp : n ≤ p) (hx : 0 ≤ x) (h : x ≤ y) :
    psi p x - psi n x ≤ psi p y - psi n y := by
  have ht := psi_rest_mono (psi_mono hp (hx.trans h)) x
  rw [clip_twice hx h,clip_twice hx h] at ht
  linarith only [ht]

private theorem imbalance_abs (p n x : ℝ) :
    |imbalance p n x| = |psi p |x| - psi n (|x|)| := by
  rw [imbalance_psi]
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn,psi_neg_right,psi_neg_right,neg_sub_neg,abs_sub_comm]

private theorem imbalance_mono (p n : ℝ) {x y : ℝ} (h : |x| ≤ |y|) :
    |imbalance p n x| ≤ |imbalance p n y| := by
  rw [imbalance_abs,imbalance_abs]
  rcases le_total n p with hp | hp
  · rw [abs_of_nonneg (sub_nonneg.mpr (psi_mono hp (abs_nonneg x))),
      abs_of_nonneg (sub_nonneg.mpr (psi_mono hp (abs_nonneg y)))]
    exact gap_mono hp (abs_nonneg x) h
  · rw [abs_of_nonpos (sub_nonpos.mpr (psi_mono hp (abs_nonneg x))),
      abs_of_nonpos (sub_nonpos.mpr (psi_mono hp (abs_nonneg y))),neg_sub,neg_sub]
    exact gap_mono hp (abs_nonneg x) h

private theorem clamp_change {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (p : ℝ) :
    |psi p y - psi p x| = |psi p y| - |psi p x| := by
  have hh (a : ℝ) (ha : 0 ≤ a) : 0 ≤ psi a x ∧ psi a x ≤ psi a y := by
    refine ⟨by simpa using psi_mono ha hx,?_⟩
    rw [psi_comm a x,psi_comm a y]
    exact psi_mono h ha
  rcases le_total 0 p with hp | hp
  · obtain ⟨lo,hi⟩ := hh p hp
    rw [abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonneg (lo.trans hi),abs_of_nonneg lo]
  · obtain ⟨lo,hi⟩ := hh (-p) (neg_nonneg.mpr hp)
    rw [psi_neg_left] at lo
    rw [psi_neg_left,psi_neg_left] at hi
    rw [abs_of_nonpos (by linarith only [hi] : psi p y - psi p x ≤ 0),
      abs_of_nonpos (by linarith only [lo,hi] : psi p y ≤ 0),
      abs_of_nonpos (by linarith only [lo] : psi p x ≤ 0)]
    ring

private theorem total_change (p : ℝ) {x y : ℝ} (h : |x| ≤ |y|) :
    total p y - total p x = |y| - |x| - |psi p |y| - psi p (|x|)| := by
  rw [total,total,rel_even,rel_even,clamp_change (abs_nonneg x) h,psi_abs,psi_abs,abs_abs,abs_abs]
  linarith only [min_add_max |p| |x|,min_add_max |p| |y|]

/-- If the absolute imbalance is unchanged, the two side sums have identical
increments. This avoids a case analysis of the breakpoints of the two clamps. -/
private theorem equal_changes {p n x y : ℝ} (h : |x| ≤ |y|)
    (he : |imbalance p n x| = |imbalance p n y|) :
    total p y - total p x = total n y - total n x := by
  rw [imbalance_abs,imbalance_abs] at he
  have hd : psi p |y| - psi p |x| = psi n |y| - psi n |x| := by
    rcases le_total n p with hp | hp
    · rw [abs_of_nonneg (sub_nonneg.mpr (psi_mono hp (abs_nonneg x))),
        abs_of_nonneg (sub_nonneg.mpr (psi_mono hp (abs_nonneg y)))] at he
      linarith only [he]
    · rw [abs_of_nonpos (sub_nonpos.mpr (psi_mono hp (abs_nonneg x))),
        abs_of_nonpos (sub_nonpos.mpr (psi_mono hp (abs_nonneg y)))] at he
      linarith only [he]
  rw [total_change p h,total_change n h,hd]

private theorem opposed {p n q m u v x y : ℝ} (hu : |u| ≤ |x|) (hv : |y| ≤ |v|)
    (h₀ : imbalance p n u + imbalance q m v = 0)
    (h₁ : imbalance p n x + imbalance q m y = 0) :
    total p x + total q y - (total p u + total q v) =
    total n x + total m y - (total n u + total m v) := by
  have hu' : |imbalance p n u| = |imbalance q m v| := by
    rw [show imbalance p n u = -imbalance q m v by linarith only [h₀],abs_neg]
  have hv' : |imbalance p n x| = |imbalance q m y| := by
    rw [show imbalance p n x = -imbalance q m y by linarith only [h₁],abs_neg]
  have hu₀ : |imbalance p n u| = |imbalance p n x| := by
    exact le_antisymm (imbalance_mono _ _ hu)
      (by rw [hu',hv']; exact imbalance_mono _ _ hv)
  have hv₀ : |imbalance q m y| = |imbalance q m v| := by rw [← hv', ← hu', hu₀]
  linarith only [equal_changes hu hu₀,equal_changes hv hv₀]

theorem cannot_reverse {p n q m u v x y : ℝ}
    (h₀ : imbalance p n u + imbalance q m v = 0)
    (h₁ : imbalance p n x + imbalance q m y = 0)
    (hp : total p u + total q v < total p x + total q y)
    (hn : total n x + total m y < total n u + total m v) : False := by
  rcases le_total |u| |x| with hu | hu <;> rcases le_total |v| |y| with hv | hv
  · exact hn.not_ge (add_le_add (total_mono n hu) (total_mono m hv))
  · linarith only [hp,hn,opposed hu hv h₀ h₁]
  · linarith only [hp,hn,opposed hu hv h₁ h₀]
  · exact hp.not_ge (add_le_add (total_mono p hu) (total_mono q hv))

end MaxFive.Rect.Neg
end
end

