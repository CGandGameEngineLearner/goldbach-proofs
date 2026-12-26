import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part08DupJumpAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part12EndJoinPairs
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part13TwoSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part15CaseSeam
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part16CaseSpareClose

/- CaseFrameModel -/
section
noncomputable section
namespace MaxFive.TwinDup.Transverse

variable {m : Twin} {a b : ℝ} {C : Chart m.oddData}
variable (P : Transverse C)

def kernel {f : X → ℝ} (p : Profile m.oddData.V f) : Bi :=
  fun x y => p.K (P.vec x y)

theorem even {f : X → ℝ} (p : Profile m.oddData.V f) : BiEven (P.kernel p) := by
  intro x y
  rw [kernel,kernel,P.vec_neg,p.core.even]

theorem cont {f : X → ℝ} (p : Profile m.oddData.V f) : BiCont (P.kernel p) :=
  p.core.shallow.cont.comp P.continuous

def arm (g : PairGate) (p : Profile m.oddData.V g.g) {θ : ℝ}
    (lo : 0 < θ) (hi : θ < 1) : Arm where
  s := g.s
  θ := θ
  b := P.row g.b
  K := P.kernel p
  sign := g.sign
  lo := lo
  hi := hi
  even := P.even p
  cont := P.cont p

def middle (g : PairGate) (p : Profile m.oddData.V g.g) (z : X) : Row :=
  P.row (p.P + p.Q z - (1/2 : ℝ) • g.delta)

variable (h : m.TwoInside a b) (F : m.Field m.oddData.V)

def model : Model where
  u := P.arm m.u F.u h.left h.left_lt
  v := P.arm m.v F.v h.right h.right_lt
  X := P.I
  Z := P.J
  H x y := P.kernel F.n x y - P.kernel F.t x y
  kt := P.kernel F.t
  kn := P.kernel F.n
  ap := P.row m.α
  am := P.row (-m.β)
  r := P.row ((2 : ℝ) • (F.n.P - F.t.P))
  t := P.row ((2 : ℝ) • F.t.P)
  n := P.row ((2 : ℝ) • F.n.P)
  ind := P.ind
  free := P.free h
  h_even x y := by simp only [P.even F.n x y,P.even F.t x y]
  t_even := P.even F.t
  n_even := P.even F.n
  t_cont := P.cont F.t
  n_cont := P.cont F.n

def site (z : X) : Site where
  u := P.middle m.u F.u z
  v := P.middle m.v F.v z
  r := P.row (F.n.P + F.n.Q z - (F.t.P + F.t.Q z))
  t := P.row (F.t.P + F.t.Q z)
  n := P.row (F.n.P + F.n.Q z)
  T := m.T z
  N := m.N z

section Arm
variable (g : PairGate) (p : Profile m.oddData.V g.g) {θ : ℝ}
variable (lo : 0 < θ) (hi : θ < 1)

theorem middle_eq (z : X) (x y : ℝ) : p.d z (P.vec x y) =
    P.kernel p x y + (P.middle g p z).at2 x y + g.delta (P.vec x y)/2 := by
  simp only [kernel,middle,P.row_at,Profile.d,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem middle_sum {z : X} (k : GeneralPoint m.oddData.V p.S z) (x y : ℝ) :
    (P.middle g p z).at2 x y + (P.middle g p (-z)).at2 x y = (P.row g.b).at2 x y := by
  simp only [middle,P.row_at,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,p.Q_neg k,PairGate.b,Gate.b_apply,p.core.odd]
  ring

theorem arm_pos (z : X) (x y w : ℝ) (e : g.w (P.vec x y) = w) :
    (P.arm g p lo hi).pos (P.middle g p z) x y w = g.s * rel (p.d z (P.vec x y)) := by
  change g.s * rel (_ + g.s*w/2) = _
  have t : g.s*w = g.delta (P.vec x y) := by
    rw [← e,g.w_apply]
    rcases g.sign with r|r <;> simp [r]
  rw [t,P.middle_eq g p]
  rfl

theorem arm_neg (z : X) (x y w : ℝ) (e : g.w (P.vec x y) = w) :
    (P.arm g p lo hi).neg (P.middle g p z) x y w =
      g.s * rel (p.d z (P.vec x y) - g.delta (P.vec x y)) := by
  change g.s * rel (P.kernel p x y + (P.middle g p z).at2 x y - g.s*w/2) = _
  have t : g.s*w = g.delta (P.vec x y) := by
    rw [← e,g.w_apply]
    rcases g.sign with r|r <;> simp [r]
  rw [t,P.middle_eq g p]
  congr 2
  ring

private theorem step_eq (g : Arm) (z : Row) (x y w : ℝ) :
    g.term z x y w = g.pos z x y w - g.neg z x y w - g.θ*w := by
  unfold Arm.term step Arm.pos Arm.neg
  rcases g.sign with r|r
  · simp only [r,one_mul]
  · simp only [r,neg_one_mul,neg_div,← sub_eq_add_neg,sub_neg_eq_add]
    ring

theorem arm_term (z : X) (x y w : ℝ) (e : g.w (P.vec x y) = w) :
    (P.arm g p lo hi).term (P.middle g p z) x y w =
      g.step (P.vec x y) (p.d z (P.vec x y)) - θ*w := by
  rw [step_eq,P.arm_pos g p lo hi z x y w e,P.arm_neg g p lo hi z x y w e]
  rfl

end Arm


theorem pair {z : X} (k : F.Good z) :
    Pair (P.model h F) (P.site F z) (P.site F (-z)) := by
  refine ⟨P.middle_sum m.u F.u k.u,P.middle_sum m.v F.v k.v,?_,?_,?_⟩
  · intro x y
    simp only [model,site,P.row_at,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul,F.n.Q_neg k.n,F.t.Q_neg k.t]
    ring
  · intro x y
    simp only [model,site,P.row_at,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,F.t.Q_neg k.t]
    ring
  · intro x y
    simp only [model,site,P.row_at,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,F.n.Q_neg k.n]
    ring

theorem loss {f : X → ℝ} (p : Profile m.oddData.V f) {z : X}
    (hz : 0 ≤ f z) (x y : ℝ) :
    (if f z = 0 then rel (-(P.kernel p x y + (P.row (p.P+p.Q z)).at2 x y)) else 0) =
      p.loss z (P.vec x y) := by
  rcases eq_or_lt_of_le hz with e|e
  · rw [ite_eq_left e.symm,p.loss_at e.symm,P.row_at,LinearMap.add_apply,← add_assoc]
    rfl
  · rw [ite_eq_right e.ne',p.loss_zero e]

theorem loss_t {z : X} (k : F.Good z) (x y : ℝ) :
    (P.model h F).A (P.site F z) x y = F.t.loss z (P.vec x y) :=
  P.loss F.t (k.zero_data h).2.2.2.2.1 x y

theorem loss_n {z : X} (k : F.Good z) (x y : ℝ) :
    (P.model h F).B (P.site F z) x y = F.n.loss z (P.vec x y) :=
  P.loss F.n (k.zero_data h).2.2.2.2.2 x y

end MaxFive.TwinDup.Transverse
end
end

/- CaseFrame -/
section
noncomputable section
namespace MaxFive.TwinDup

variable {m : Twin} {a b : ℝ}

theorem Transverse.fit {C : Chart m.oddData} (P : Transverse C) (h : m.TwoInside a b)
    (he : m.e = 0) (hf : m.f = 0) (F : m.Field m.oddData.V) {z : X} (k : F.Good z)
    {M : Bi} (j : ∀ x y, peakJet z (P.vec x y) = M x y) :
    Fit (P.model h F) (P.site F z) M := by
  obtain ⟨ht,hn⟩ := (k.zero_data h).2.2.2.2
  refine ⟨ht,hn,?_,?_,?_⟩
  · intro x y
    rw [← j,Twin.Field.two_plus h k,P.loss_t h F k]
    simp only [model,site,P.arm_pos m.u F.u h.left h.left_lt z x y x (P.u_at x y),
      P.arm_pos m.v F.v h.right h.right_lt z x y y (P.v_at x y),
      P.row_at,LinearMap.sub_apply,LinearMap.add_apply,kernel,Twin.Field.ap,he,hf,Profile.d]
    ring
  · intro x y
    rw [← j,Twin.Field.two_minus h k,P.loss_n h F k]
    simp only [model,site,P.arm_neg m.u F.u h.left h.left_lt z x y x (P.u_at x y),
      P.arm_neg m.v F.v h.right h.right_lt z x y y (P.v_at x y),
      P.row_at,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,kernel,
      Twin.Field.am,he,hf,Profile.d]
    ring
  · intro x y
    rw [Model.f,P.loss_t h F k,P.loss_n h F k,← Twin.Field.total,
      Twin.Field.two_balance h k,P.d_at h]
    simp only [model,site,P.arm_term m.u F.u h.left h.left_lt z x y x (P.u_at x y),
      P.arm_term m.v F.v h.right h.right_lt z x y y (P.v_at x y)]
    ring

theorem frame_exists (h : m.TwoInside a b) (he : m.e = 0) (hf : m.f = 0)
    (C : Chart m.oddData) (ha : C.α = 1) : Nonempty (Frame C) := by
  obtain ⟨F,hF⟩ := field_near C
  obtain ⟨P⟩ := Transverse.exists_of_two h ha
  refine ⟨{
    D := P.model h F
    F := F
    site := fun s t => P.site F (C.y s t 0 0)
    vec := P.vec
    ha := ha
    he := he
    hf := hf
    specT := fun _ _ => rfl
    specN := fun _ _ => rfl
    exactH := fun _ _ => rfl
    fitL := fun _ _ k hs => P.fit h he hf F k (P.peakL hs)
    fit0 := fun _ _ k hs => P.fit h he hf F k (P.peak0 hs)
    pair := ?_
    good_near := ?_
    vec_eq := fun _ _ => rfl
    wu := P.u_at
    wv := P.v_at
    bu := fun x y => (P.row_at m.u.b x y).symm
    bv := fun x y => (P.row_at m.v.b x y).symm
    su := rfl
    sv := rfl
    d := P.d_at h
    siteU := fun s t => P.middle_eq m.u F.u (C.y s t 0 0)
    siteV := fun s t => P.middle_eq m.v F.v (C.y s t 0 0)
    }⟩
  · intro s t k
    simpa only [C.y_neg,neg_zero] using P.pair h F k
  · intro s t ht
    simpa only [C.y_center ha] using hF s t ht

end MaxFive.TwinDup
end
end

/- TwinDup -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive

namespace TwinDup.Frame
variable {m : Twin} {C : Chart m.oddData} (A : Frame C)
variable {a b t : ℝ}

theorem dead_pos (h : m.TwoInside a b) (c : A.Clean) (ht : |t|=1) :
    (A.site 1 t).T=0 := by
  rcases (A.nonneg 1 t).1.eq_or_lt with f|g
  · exact f.symm
  obtain ⟨e,⟨p,n,he,he'⟩,u,v⟩ :=
    ((A.near_all (s:=1) ht).and (pos_sides (A.contTN t).1 g)).exists
  have q := A.sq_pos ht p n he he'
  have k := A.either h c abs_one ht he he'
  exact (q.active_pos (A.two_sides h c _ _) (A.two_sides h c _ _) v u k.1.symm).elim

theorem dead_neg (h : m.TwoInside a b) (c : A.Clean) (ht : |t|=1) :
    (A.site (-1) t).T=0 := by
  rcases (A.nonneg (-1) t).1.eq_or_lt with f|g
  · exact f.symm
  have opp : 0 < (A.site 1 (-t)).N := by
    simpa only [neg_neg] using g.trans_le (A.two_sides h c (-1) t).2
  have j := A.junction h (σ:= -1) ht g (.inr ⟨rfl,opp⟩)
  obtain ⟨e,⟨p,n,he,he'⟩,⟨u,v⟩,⟨z⟩⟩ :=
    ((A.near_all (s:= -1) ht).and ((pos_sides (A.contTN t).1 g).and j)).exists
  have q := A.sq_neg ht p n he he'
  have k := A.either h c (by norm_num : |(-1:ℝ)|=1) ht he he'
  exact (q.active_neg (A.two_sides h c _ _) (A.two_sides h c _ _) u v k.1 z).elim

theorem dead (h : m.TwoInside a b) (c : A.Clean) (s t : ℝ) (hs : |s|=1) (ht : |t|=1) :
    (A.site s t).T=0 := by
  rcases le_total 0 s with p|p
  · rw [abs_of_nonneg p] at hs
    rw [hs]
    exact A.dead_pos h c ht
  rw [abs_of_nonpos p] at hs
  rw [show s = -1 by linarith only [hs]]
  exact A.dead_neg h c ht

include A

theorem impossible (h : m.TwoInside a b) : False := by
  have c := A.clean_all h
  have d := A.inactive (A.dead h c)
  have n := A.sum_eq h 1 1
  rw [abs_one,max_self] at n
  have pos : 0 < (A.site 1 1).N ∨ 0 < (A.site (-1) (-1)).N := by
    by_contra! f
    linarith only [n,f.1,f.2,(A.nonneg 1 1).1,(A.nonneg (-1) (-1)).1]
  rcases pos with f|f
  · obtain ⟨e,⟨p,m₀,he,he'⟩,u,v⟩ :=
      ((A.near_all (s:=1) abs_one).and (pos_sides (A.contTN 1).2 f)).exists
    have q := A.sq_pos abs_one p m₀ he he'
    have k := (A.either h c abs_one abs_one he he').2
    apply q.plain (A.two_sides h c _ _) (A.two_sides h c _ _) (d _ _) (d _ _) (.inl v) (.inl u)
    exact k.elim (fun z => .inr ⟨u,z⟩) (fun z => .inl ⟨v,z⟩)
  have g : Continuous (fun s : ℝ => (A.site (-s) (-1)).N) :=
    (A.contTN (-1)).2.comp continuous_neg
  obtain ⟨e,⟨p,m₀,he,he'⟩,u,v⟩ :=
    ((A.near_all (s:=1) abs_one).and (pos_sides g (s:=1) f)).exists
  have q := A.sq_pos abs_one p m₀ he he'
  have k := (A.either h c abs_one abs_one he he').1
  apply q.plain (A.two_sides h c _ _) (A.two_sides h c _ _) (d _ _) (d _ _) (.inr v) (.inr u)
  exact k.elim (fun z => .inr ⟨z,u⟩) (fun z => .inl ⟨z,v⟩)

end TwinDup.Frame

theorem Twin.TwoInside.duplicate {m : Twin} {a b : ℝ} (h : m.TwoInside a b)
    (he : m.e = 0) (hf : m.f = 0) (C : Chart m.oddData) (ha : C.α=1) : False := by
  obtain ⟨A⟩ := TwinDup.frame_exists h he hf C ha
  exact A.impossible h

end MaxFive
end
end

/- TwoRegular -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

open Filter
open scoped Topology
namespace Regular
variable (C : Chart m.oddData) {r t : ℝ}

structure Path {m : Twin} (C : Chart m.oddData) (F : m.Field m.oddData.V)
    (a b : ℝ) : Prop extends Plane m a b m.oddData.V where
  regular : C.α < 1
  good : ∀ t : ℝ, t ≠ 0 → ∀ᶠ r : ℝ in 𝓝[≠] 0, F.Good (x C (1+r) t)

variable {C} {F : m.Field m.oddData.V} (d : Path C F a b)

def Sides (C : Chart m.oddData) (F : m.Field m.oddData.V) (r t : ℝ) :=
  F.Good (x C (1+r) t) ∧ F.Good (x C (1-r) t) ∧ 0 < r ∧ r < 1

lemma line (C : Chart m.oddData) (t : ℝ) : Continuous fun s => x C s t := by
  simp only [x,C.x_expand]
  fun_prop

lemma stay {g : X → ℝ} (C : Chart m.oddData) (c : Continuous g) (h : 0 < g (x C 1 t)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < g (x C (1+r) t) ∧ 0 < g (x C (1-r) t) :=
  TwinDup.pos_sides (f := fun s => g (x C s t)) (s := 1) (c.comp (line C t)) h

namespace Path
include d

lemma nearby (ht : t = 1 ∨ t = -1) : ∀ᶠ r : ℝ in 𝓝[>] 0, Sides C F r t := by
  have g := d.good t (by rcases ht with h|h <;> norm_num [h])
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have p : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := eventually_mem_nhdsWithin
  have u : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,p.mono fun _ k => k.ne'⟩
  have v : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.neg,p.mono fun _ k => (neg_lt_zero.mpr k).ne⟩
  exact (u.eventually g).and ((v.eventually g).and (p.and (h.eventually (gt_mem_nhds zero_lt_one))))

lemma bound (ht : t = 1 ∨ t = -1) : |m.α (x C 1 t)| ≤ 1 := by
  have e : max |(1:ℝ)| |t| = 1 := by rcases ht with h|h <;> norm_num [h]
  obtain ⟨u,v⟩ := absolute_peak C e
  refine d.upper (C.x_kernel _ _ _) u v zero_lt_one ?_ ?_
  · rintro ⟨p,q⟩
    obtain ⟨r,⟨k,l,i,j⟩,⟨pt,qt⟩,pn,qn⟩ :=
      ((d.nearby ht).and ((stay C m.shT.cont p).and
        (stay (g := fun x => m.N (-x)) C (m.shN.cont.comp continuous_neg) q))).exists
    exact d.no_cross (sep C) k l (left_pair C d.regular ht i j)
      (right_pair C d.regular ht i j) pt pn qt qn
  rintro ⟨p,q⟩
  obtain ⟨r,⟨k,l,i,j⟩,⟨pt,qt⟩,pn,qn⟩ :=
    ((d.nearby ht).and ((stay (g := fun x => m.T (-x)) C (m.shT.cont.comp continuous_neg) p).and
      (stay C m.shN.cont q))).exists
  exact d.no_cross (sep C) k.neg l.neg (left_pair C d.regular ht i j).neg
    (right_pair C d.regular ht i j).neg pt (by rw [neg_neg];exact pn) qt (by rw [neg_neg];exact qn)

lemma weight : |m.α C.S| + |m.α C.T| ≤ 1 := by
  have p := d.bound (t := 1) (.inl rfl)
  have q := d.bound (t := -1) (.inr rfl)
  simp [x,C.x_expand] at p q
  exact diamond p (by simpa [sub_eq_add_neg] using q)

end Path


namespace Path

lemma coord (C : Chart m.oddData) (L : Form X) (s t : ℝ) :
    L (x C s t) = s * L C.S + t * L C.T := by
  simp [x,C.x_expand]

include d

lemma allowed {s D : ℝ} (e : max |s| |t| = D) (i : 0 < D) : m.Cap (x C s t) := by
  obtain ⟨p,q⟩ := absolute_peak C e
  apply d.weak (C.x_kernel 0 s t) p q i
  change |m.α (x C s t)| ≤ D
  rw [coord]
  exact est d.weight ((le_max_left _ _).trans_eq e) ((le_max_right _ _).trans_eq e)

lemma alive {s D : ℝ} (e : max |s| |t| = D)
    (p : |s * m.α C.S + t * m.α C.T| < D) : m.Strong (x C s t) := by
  obtain ⟨u,v⟩ := absolute_peak C e
  apply d.strong_of_lt (C.x_kernel 0 s t) u v
  change |m.α (x C s t)| < D
  rwa [coord]

theorem sample (ht : t = 1 ∨ t = -1) (s : Sides C F r t) :
    Samples F (first C) (second C) (x C (1+r) t) (x C (1-r) t) := by
  obtain ⟨k,l,u,v⟩ := s
  have ht' : |t| = 1 := by rcases ht with h|h <;> norm_num [h]
  have e : max |1+r| |t| = 1+r := by
    rw [ht',abs_of_pos (by linarith : 0 < 1+r),max_eq_left (by linarith)]
  have f : max |1-r| |t| = 1 := by
    rw [ht',abs_of_pos (by linarith : 0 < 1-r),max_eq_right (by linarith)]
  exact ⟨sep C,k,l,left_pair C d.regular ht u v,right_pair C d.regular ht u v,
    d.allowed e (by linarith),d.allowed f zero_lt_one,
    (strict_est d.weight ht u v).imp (d.alive e) (d.alive f)⟩

lemma no_corner (ht : t = 1 ∨ t = -1) :
    m.T (x C 1 t) = 0 ∧ m.T (-(x C 1 t)) = 0 := by
  have a := (d.net_on (C.x_kernel 0 1 t)).1
  have b := (d.net_on (m.oddData.V.neg_mem (C.x_kernel 0 1 t))).1
  constructor
  · apply le_antisymm _ a
    by_contra! h
    obtain ⟨r,s,p,q⟩ := ((d.nearby ht).and (stay C m.shT.cont h)).exists
    exact (d.sample ht s).no_positive d.toPlane p q
  apply le_antisymm _ b
  by_contra! h
  obtain ⟨r,s,p,q⟩ := ((d.nearby ht).and
    (stay (g := fun x => m.T (-x)) C (m.shT.cont.comp continuous_neg) h)).exists
  exact (d.sample ht s).neg.no_positive d.toPlane p q

lemma vanishes (ht : t = 1 ∨ t = -1) :
    m.shT.oddForm C.S + t * m.shT.oddForm C.T = 0 := by
  obtain ⟨u,v⟩ := d.no_corner ht
  have e := coord C m.shT.oddForm 1 t
  rw [m.shT.oddForm_apply,u,v,sub_self,one_mul] at e
  exact e.symm

lemma symmetric (s t : ℝ) : m.T (x C s t) = m.T (-x C s t) := by
  have u := d.vanishes (t := 1) (.inl rfl)
  have v := d.vanishes (t := -1) (.inr rfl)
  have h : m.shT.oddForm C.S = 0 := by linarith only [u,v]
  have k : m.shT.oddForm C.T = 0 := by linarith only [u,v]
  apply sub_eq_zero.mp
  rw [← m.shT.oddForm_apply,coord,h,k,mul_zero,mul_zero,add_zero]

theorem contradiction : False := by
  obtain ⟨r,hr⟩ := (d.nearby (t := 1) (.inl rfl)).exists
  exact (d.sample (.inl rfl) hr).no_even d.toPlane (d.symmetric _ _) (d.symmetric _ _)

end Path

theorem refute (h : m.TwoInside a b) (ha : C.α < 1) : False := by
  obtain ⟨F,g⟩ := TwinDup.field_near C
  have d : Path C F a b := ⟨⟨h,rfl⟩,ha,g 1⟩
  exact d.contradiction

end Regular

namespace TwoInside

theorem normalized (h : m.TwoInside a b) (e : m.e = 0) (f : m.f = 0) : False := by
  obtain ⟨C⟩ := m.oddData.exists_chart
  rcases C.alpha_le_one.eq_or_lt with ha|ha
  · exact h.duplicate e f C ha
  exact Regular.refute h ha

theorem normalized_left (h : m.TwoInside a b) (e : m.e = 0) : False := by
  rcases m.hf with f|f
  · exact h.normalized e f
  have k : m.flipV.TwoInside a (1-b) :=
    ⟨h.toRectangle.flipV,h.left,sub_pos.mpr h.right_lt,h.left_lt,sub_lt_self _ h.right⟩
  apply k.normalized e
  change 1 - m.f = 0
  rw [f,sub_self]

theorem impossible (h : m.TwoInside a b) : False := by
  rcases m.he with e|e
  · exact h.normalized_left e
  have k : m.flip.TwoInside (1-a) b :=
    ⟨h.toRectangle.flip,sub_pos.mpr h.left_lt,h.right,sub_lt_self _ h.left,h.right_lt⟩
  apply k.normalized_left
  change 1 - m.e = 0
  rw [e,sub_self]

end TwoInside

end MaxFive.Twin
end
end

/- ParLowerKink -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.ParLower

structure Witness (o : OddData) where
  x : X
  z : X
  r : X
  d : X
  i : Fin 5
  j : Fin 5
  k : Fin 5
  vx : o.v x = 0
  vz : o.v z = 0
  vr : o.v r = 0
  vd : o.v d = 0
  ux : o.u x = o.u r
  uz : o.u z = o.u r
  lx : o.L x = o.L r
  lz : o.L z = o.L r
  fx : peak5 x - peak5 (-x) < peak5 r - peak5 (-r)
  fz : peak5 z - peak5 (-z) < peak5 r - peak5 (-r)
  tie : x i = x j
  buried : z i = z j
  high : ∀ l, l ≠ i → l ≠ j → x l < x i
  unique : ∀ l, l ≠ k → z l < z k
  slope : d i ≠ d j

variable {o : OddData} {f g : X → ℝ}

private lemma approach (x z : X) :
    Tendsto (fun c : ℝ => x + c • z) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := z)))

private lemma near_lt (hf : Shallow f) (hg : Shallow g) {x : X} (e : f x < g x)
    (z : X) : ∀ᶠ t : ℝ in 𝓝[>] 0, f (x + t • z) < g (x + t • z) :=
  (approach x z).eventually (hf.cont.continuousAt.eventually_lt hg.cont.continuousAt e)

private lemma near_coord {x : X} {i j : Fin 5} (e : x i < x j) (z : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (x + t • z) i < (x + t • z) j :=
  (approach x z).eventually
    ((continuous_apply i).continuousAt.eventually_lt (continuous_apply j).continuousAt e)

private lemma near_kink (hf : Shallow f) (hg : Shallow g)
    (hm : ∀ x, o.v x = 0 → peak5 x = min (f x) (g x)) {x : X}
    (e : f x < g x) (vx : o.v x = 0) {d : X} (vd : o.v d = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Four.kink f x d t =
      t * (peakJet x d + peakJet x (-d)) := by
  filter_upwards [near_lt hf hg e d,near_lt hf hg e (-d),
    Jet.full_peak x d, Jet.full_peak x (-d)] with t hp hn up un
  have act {w : X} (ew : f w < g w) (vw : o.v w = 0) : f w = fullPeak w :=
    ((hm w vw).trans (min_eq_left ew.le)).symm
  rw [Four.kink,neg_smul,← smul_neg,act hp (by simp [map_add,map_smul,vx,vd]),
    act hn (by simp [map_add,map_smul,vx,vd]),act e vx,up,un]
  ring

private lemma fire (hm : ∀ x, o.v x = 0 → peak5 x = min (f x) (g x))
    {x : X} (vx : o.v x = 0) (p : peak5 x - peak5 (-x) < g x - g (-x)) :
    f x < g x := by
  have lo := (hm (-x) (by rw [map_neg,vx,neg_zero])).trans_le (min_le_right _ _)
  by_contra! h
  rw [hm x vx,min_eq_right h] at p
  linarith only [lo,p]

private lemma clash (w : Witness o) (hf : Shallow f) (hg : Shallow g)
    (hm : ∀ x, o.v x = 0 → peak5 x = min (f x) (g x))
    (fx : f w.x < g w.x) (fz : f w.z < g w.z) : False := by
  have ax : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ l, l ≠ w.i → l ≠ w.j →
      (w.x+c • w.z) l < (w.x+c • w.z) w.i := by
    refine eventually_all.mpr fun l => ?_
    by_cases h : l = w.i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    by_cases j : l = w.j
    · exact Eventually.of_forall fun _ _ j' => (j' j).elim
    exact (near_coord (w.high l h j) w.z).mono fun _ u _ _ => u
  have az : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ l, l ≠ w.k →
      (w.z+c • w.x) l < (w.z+c • w.x) w.k := by
    refine eventually_all.mpr fun l => ?_
    by_cases h : l = w.k
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (near_coord (w.unique l h) w.x).mono fun _ u _ => u
  obtain ⟨c,cx,cz,px,pz,hh⟩ := (ax.and (az.and ((near_lt hf hg fx w.z).and
    ((near_lt hf hg fz w.x).and (Four.kink_exchange hf w.x w.z w.d))))).exists
  have ex := near_kink hf hg hm px (by simp [map_add,map_smul,w.vx,w.vz]) w.vd
  have ez := near_kink hf hg hm pz (by simp [map_add,map_smul,w.vx,w.vz]) w.vd
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hx,hz,he⟩ := (pos.and (ex.and (ez.and hh))).exists
  have eq : (w.x+c • w.z) w.i = (w.x+c • w.z) w.j := by
    simp only [Pi.add_apply,Pi.smul_apply,w.tie,w.buried]
  rw [hx,hz,peakJet_two eq cx,peakJet_one cz] at he
  have a := mul_left_cancel₀ ht.ne' he
  simp only [Pi.neg_apply, add_neg_cancel] at a
  rcases lt_or_gt_of_ne w.slope with h|h
  · linarith only [a,h,le_max_right (w.d w.i) (w.d w.j),le_max_left (-w.d w.i) (-w.d w.j)]
  · linarith only [a,h,le_max_left (w.d w.i) (w.d w.j),le_max_right (-w.d w.i) (-w.d w.j)]

private lemma transfer (w : Witness o) (hf : Shallow f) (hg : Shallow g)
    (hm : ∀ x, o.v x = 0 → peak5 x = min (f x) (g x))
    (heq : ∀ x ∈ o.V, f x - f (-x) = g x - g (-x))
    (hr : peak5 w.r - peak5 (-w.r) ≤ g w.r - g (-w.r)) : False := by
  have p (x : X) (vx : o.v x = 0) (ux : o.u x = o.u w.r) (lx : o.L x = o.L w.r)
      (fx : peak5 x - peak5 (-x) < peak5 w.r - peak5 (-w.r)) : f x < g x := by
    have vz : x-w.r ∈ o.V := (o.mem_V _).mpr
      ⟨by rw [map_sub,ux,sub_self], by rw [map_sub,vx,w.vr,sub_zero]⟩
    have hv : g (x-w.r) - g (-(x-w.r)) = o.L (x-w.r) := by
      obtain ⟨_,b⟩ := (o.mem_V _).mp vz
      have k := o.odd_on_V _ vz
      rw [hm _ b,hm _ (by rw [map_neg,b,neg_zero])] at k
      have j := heq _ vz
      rcases le_total (f (x-w.r)) (g (x-w.r)) with l|l
      · rw [min_eq_left l,min_eq_left (by linarith only [j,l])] at k
        exact j.symm.trans k
      · rw [min_eq_right l,min_eq_right (by linarith only [j,l])] at k
        exact k
    rw [← hg.oddForm_apply,map_sub,hg.oddForm_apply,hg.oddForm_apply] at hv
    have z : o.L (x-w.r) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr lx
    apply fire hm vx
    linarith only [hv,z,fx,hr]
  exact clash w hf hg hm (p _ w.vx w.ux w.lx w.fx) (p _ w.vz w.uz w.lz w.fz)

theorem obstruction (w : Witness o) (hf : Shallow f) (hg : Shallow g)
    (hm : ∀ x, o.v x = 0 → peak5 x = min (f x) (g x))
    (heq : ∀ x ∈ o.V, f x - f (-x) = g x - g (-x)) : False := by
  have vr' : o.v (-w.r) = 0 := by rw [map_neg,w.vr,neg_zero]
  rcases le_total (g (-w.r)) (f (-w.r)) with h|h
  · apply transfer w hf hg hm heq
    rw [hm _ w.vr,hm _ vr',min_eq_right h]
    exact sub_le_sub (min_le_right _ _) le_rfl
  · apply transfer w hg hf (fun x e => (hm x e).trans (min_comm _ _))
      (fun x e => (heq x e).symm)
    rw [hm _ w.vr,hm _ vr',min_eq_left h]
    exact sub_le_sub (min_le_left _ _) le_rfl

end MaxFive.ParLower
end
end

/- ParLowerChart -/
section
noncomputable section
namespace MaxFive.ParLower
variable {o : OddData} (C : Chart o)

private lemma upper {δ s t z h k : ℝ} (h₁ : δ+|s| ≤ h) (h₂ : -δ+|t| ≤ h)
    (h₃ : z+C.α*s+C.β*t ≤ h) (hk : k ≤ -δ+|s| ∨ k ≤ δ+|t|) :
    peak5 (C.x 0 δ s t z) - peak5 (-C.x 0 δ s t z) ≤ h-k := by
  rw [C.peak_x,C.peak_neg_x,zero_add,neg_zero,zero_add]
  refine sub_le_sub (max_le (max_le h₁ h₂) h₃) (le_max_of_le_left ?_)
  exact hk.elim le_max_of_le_left le_max_of_le_right

private lemma lower {δ s t z h k : ℝ} (h₁ : -δ+|s| ≤ k) (h₂ : δ+|t| ≤ k)
    (h₃ : -z-C.α*s-C.β*t ≤ k) (hh : h ≤ δ+|s| ∨ h ≤ -δ+|t|) :
    h-k ≤ peak5 (C.x 0 δ s t z) - peak5 (-C.x 0 δ s t z) := by
  rw [C.peak_x,C.peak_neg_x,zero_add,neg_zero,zero_add]
  refine sub_le_sub (le_max_of_le_left ?_) (max_le (max_le h₁ h₂) h₃)
  exact hh.elim le_max_of_le_left le_max_of_le_right

private lemma first {r : ℝ} (hr : r < 1) (h : o.v C.D + r*o.v C.Z = 0) :
    Nonempty (Witness o) := by
  let R := 3 + |r|
  have hR : 3 ≤ R := by unfold R; linarith only [abs_nonneg r]
  have rR : -r ≤ R-1 := by unfold R; linarith only [neg_le_abs r]
  have eR : |R| = R := abs_of_pos (by linarith only [hR])
  have lo : (1+R)-(-1+R) ≤ peak5 (C.x 0 1 R 0 r) - peak5 (-C.x 0 1 R 0 r) := by
    apply lower
    · rw [eR]
    · rw [abs_zero]; linarith only [hR]
    · rw [mul_zero,sub_zero]
      linarith only [rR, mul_nonneg C.alpha_nonneg (show 0 ≤ R by linarith only [hR])]
    · left; rw [eR]
  refine ⟨{
    x := C.x 0 1 0 0 r, z := C.x 0 1 0 6 r, r := C.x 0 1 R 0 r, d := C.S
    i := C.π 0, j := C.π 1, k := C.π 2
    vx := by rw [C.v_x,one_mul,h]
    vz := by rw [C.v_x,one_mul,h]
    vr := by rw [C.v_x,one_mul,h]
    vd := by simp [Chart.S,C.v_x]
    ux := by rw [C.u_x,C.u_x]
    uz := by rw [C.u_x,C.u_x]
    lx := by rw [C.L_x,C.L_x]
    lz := by rw [C.L_x,C.L_x]
    fx := ?_, fz := ?_
    tie := by simp [C.x0,C.x1]
    buried := by simp [C.x0,C.x1]
    high := ?_, unique := ?_
    slope := by norm_num [Chart.S,C.x0,C.x1] }⟩
  · refine lt_of_le_of_lt (upper C (h := 1) (k := 1) ?_ ?_ ?_ ?_) (lt_of_lt_of_le ?_ lo)
    all_goals norm_num
    linarith only [hr]
  · refine lt_of_le_of_lt (upper C (h := 5) (k := 7) ?_ ?_ ?_ ?_) (lt_of_lt_of_le ?_ lo)
    all_goals norm_num
    linarith only [hr,C.beta_le_half]
  · intro l i j
    obtain ⟨b,rfl⟩ := C.π.surjective l
    fin_cases b <;> first | exact (i rfl).elim | exact (j rfl).elim | norm_num [Chart.x,Chart.raw]
    linarith only [hr]
  · intro l k
    obtain ⟨b,rfl⟩ := C.π.surjective l
    fin_cases b <;> first | exact (k rfl).elim | norm_num [Chart.x,Chart.raw]
    linarith only [hr,C.beta_le_half]

private lemma last {r : ℝ} (hr : 1 ≤ r) (h : o.v C.D + r*o.v C.Z = 0) :
    Nonempty (Witness o) := by
  let R := 3 + r
  have hR : 4 ≤ R := by unfold R; linarith only [hr]
  have rR : r ≤ R-1 := by unfold R; linarith
  have eR : |R| = R := abs_of_pos (by linarith only [hR])
  have lo : (1+R)-(-1+R) ≤ peak5 (C.x 0 (-1) 0 R (-r)) - peak5 (-C.x 0 (-1) 0 R (-r)) := by
    apply lower
    · rw [abs_zero]; linarith only [hR]
    · rw [eR]
    · rw [neg_neg,mul_zero,sub_zero]
      linarith only [rR,mul_nonneg C.beta_nonneg (show 0 ≤ R by linarith only [hR])]
    · right; rw [eR, neg_neg]
  have hv (s t : ℝ) : o.v (C.x 0 (-1) s t (-r)) = 0 := by
    rw [C.v_x,neg_one_mul,neg_mul]
    linarith only [h]
  refine ⟨{
    x := C.x 0 (-1) 0 0 (-r), z := C.x 0 (-1) (-4) 0 (-r), r := C.x 0 (-1) 0 R (-r), d := C.T
    i := C.π 2, j := C.π 3, k := C.π 1
    vx := hv _ _, vz := hv _ _, vr := hv _ _
    vd := by simp [Chart.T,C.v_x]
    ux := by rw [C.u_x,C.u_x]
    uz := by rw [C.u_x,C.u_x]
    lx := by rw [C.L_x,C.L_x]
    lz := by rw [C.L_x,C.L_x]
    fx := ?_, fz := ?_
    tie := by simp [C.x2,C.x3]
    buried := by simp [C.x2,C.x3]
    high := ?_, unique := ?_
    slope := by norm_num [Chart.T,C.x2,C.x3] }⟩
  · refine lt_of_le_of_lt (upper C (h := 1) (k := 1) ?_ ?_ ?_ ?_) (lt_of_lt_of_le ?_ lo)
    all_goals norm_num
    linarith only [hr]
  · refine lt_of_le_of_lt (upper C (h := 3) (k := 5) ?_ ?_ ?_ ?_) (lt_of_lt_of_le ?_ lo)
    all_goals norm_num
    linarith only [hr,C.alpha_nonneg]
  · intro l i j
    obtain ⟨b,rfl⟩ := C.π.surjective l
    fin_cases b <;> first | exact (i rfl).elim | exact (j rfl).elim | norm_num [Chart.x,Chart.raw]
    linarith only [hr]
  · intro l k
    obtain ⟨b,rfl⟩ := C.π.surjective l
    fin_cases b <;> first | exact (k rfl).elim | norm_num [Chart.x,Chart.raw]
    linarith only [hr,C.alpha_nonneg]

private lemma vertical (h : o.v C.Z = 0) : Nonempty (Witness o) := by
  have lo : 1 - 0 ≤ peak5 C.Z - peak5 (-C.Z) := by
    rw [Chart.Z,C.peak_x,C.peak_neg_x]
    norm_num
  refine ⟨{
    x := C.x 0 0 (-2) (-2) 1, z := C.x 0 0 (-1/4) (-1/4) 1, r := C.Z, d := C.S
    i := C.π 1, j := C.π 3, k := C.π 4
    vx := by simp [C.v_x,h]
    vz := by simp [C.v_x,h]
    vr := h
    vd := by simp [Chart.S,C.v_x]
    ux := by simp [C.u_x]
    uz := by simp [C.u_x]
    lx := by simp [C.L_x]
    lz := by simp [C.L_x]
    fx := ?_, fz := ?_
    tie := by norm_num [C.x1,C.x3]
    buried := by norm_num [C.x1,C.x3]
    high := ?_, unique := ?_
    slope := by norm_num [Chart.S,C.x1,C.x3] }⟩
  · refine lt_of_le_of_lt (upper C (h := 2) (k := 2) ?_ ?_ ?_ ?_) (lt_of_lt_of_le ?_ lo)
    all_goals norm_num
    linarith only [C.alpha_nonneg,C.beta_nonneg]
  · refine lt_of_le_of_lt (upper C (h := 1) (k := 1/4) ?_ ?_ ?_ ?_) (lt_of_lt_of_le ?_ lo)
    all_goals norm_num
    linarith only [C.alpha_nonneg,C.beta_nonneg]
  · intro l i j
    obtain ⟨b,rfl⟩ := C.π.surjective l
    fin_cases b <;> first | exact (i rfl).elim | exact (j rfl).elim | norm_num [Chart.x,Chart.raw]
    linarith only [C.alpha_nonneg,C.beta_nonneg]
  · intro l k
    obtain ⟨b,rfl⟩ := C.π.surjective l
    fin_cases b <;> first | exact (k rfl).elim | norm_num [Chart.x,Chart.raw]
    all_goals linarith only [C.sum_le]

theorem witness (o : OddData) : Nonempty (Witness o) := by
  obtain ⟨C⟩ := o.exists_chart
  by_cases h : o.v C.Z = 0
  · exact vertical C h
  let r := -o.v C.D / o.v C.Z
  have e : o.v C.D + r * o.v C.Z = 0 := by
    rw [show r * o.v C.Z = -o.v C.D from div_mul_cancel₀ _ h, add_neg_cancel]
  rcases lt_or_ge r 1 with k|k
  · exact first C k e
  · exact last C k e

end MaxFive.ParLower
end
end

/- ParLower -/
section
noncomputable section
namespace MaxFive
namespace ParLower

private lemma upper_extend {w L u : Form X} (hw : w ≠ 0) (ew : w unit5 = 0)
    (eL : L unit5 = 2) (eu : u unit5 = 0)
    (upper : ∀ x, w x = 0 → peak5 x - peak5 (-x) - L x ≤ rel (u x)) :
    ∃ o : OddData, (∀ x, o.v x = 0 ↔ w x = 0) ∧
      (∀ x, w x = 0 → o.u x = u x ∧ o.L x = L x) := by
  obtain ⟨z,hz⟩ := Twin.exists_one hw
  let P : X →ₗ[ℝ] X := LinearMap.id - w.smulRight z
  have ep (x : X) : P x = x - w x • z := rfl
  have pw (x : X) : w (P x) = 0 := by
    rw [ep,map_sub,map_smul,hz,smul_eq_mul,mul_one,sub_self]
  have idp (x : X) (h : w x = 0) : P x = x := by rw [ep,h,zero_smul,sub_zero]
  let k := peak5 (fun i => |z i|) + 1
  have hz' (i : Fin 5) : |z i| < k :=
    lt_add_of_le_of_pos (peak5_ge (fun i => |z i|) i) zero_lt_one
  have pos : 0 < k := lt_of_le_of_lt (abs_nonneg _) (hz' 0)
  have bound (x : X) (i : Fin 5) : w x * z i ≤ k * |w x| := by
    calc
      _ ≤ |w x * z i| := le_abs_self _
      _ = |z i| * |w x| := by rw [abs_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hz' i).le (abs_nonneg _)
  have lip (x : X) : peak5 x - peak5 (-x) - (peak5 (P x) - peak5 (-P x)) ≤
      2*k*|w x| := by
    obtain ⟨i,hi⟩ := peak5_at x
    obtain ⟨j,hj⟩ := peak5_at (-P x)
    have q : (P x) i = x i - w x * z i := by rw [ep]; rfl
    have r : (-P x) j = -(x j - w x * z j) := by rw [ep]; rfl
    have f := peak5_ge (P x) i
    have g := peak5_ge (-x) j
    rw [q] at f
    rw [Pi.neg_apply] at g
    rw [r] at hj
    linarith only [hi,hj,f,g,bound x i,bound x j]
  let A := L.comp P - (2*k) • w
  let B := u.comp P
  let C := (4*k) • w
  have ah : A unit5 = 2 := by
    simp only [A,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      idp _ ew,eL,ew,smul_zero,sub_zero]
  have bh : B unit5 = 0 := by rw [show B unit5 = u (P unit5) from rfl,idp _ ew,eu]
  have ch (x : X) : C x = 0 ↔ w x = 0 := by
    change 4*k*w x = 0 ↔ w x = 0
    exact mul_eq_zero.trans (or_iff_right (mul_ne_zero (by norm_num) pos.ne'))
  have h (x : X) : peak5 x - peak5 (-x) - A x ≤ rel (B x) + rel (C x) := by
    change peak5 x - peak5 (-x) - (L (P x) - 2*k*w x) ≤ rel (u (P x)) + rel (4*k*w x)
    have l := lip x
    have j := upper (P x) (pw x)
    rcases le_total 0 (w x) with hx|hx
    · rw [abs_of_nonneg hx] at l
      linarith only [l,j,le_rel (4*k*w x)]
    · rw [abs_of_nonpos hx] at l
      linarith only [l,j,rel_nonneg (4*k*w x)]
  refine ⟨OddData.ofUpper A B C ah bh ((ch _).mpr ew) h,ch,fun x e => ?_⟩
  change u (P x) = u x ∧ L (P x) - 2*k*w x = L x
  rw [idp _ e,e,mul_zero,sub_zero]
  exact ⟨rfl,rfl⟩

/-- A maximum of five coordinates on a hyperplane through the diagonal
cannot be the minimum of two shallow functions with the given odd slopes. -/
theorem no_min {w : Form X} (hw : w ≠ 0) (ew : w unit5 = 0)
    {f g : X → ℝ} (hf : Shallow f) (hg : Shallow g)
    (ef : hf.oddForm unit5 = 2) (eg : hg.oddForm unit5 = 2)
    (hm : ∀ x, w x = 0 → peak5 x = min (f x) (g x)) : False := by
  let u := hg.oddForm - hf.oddForm
  have eu : u unit5 = 0 := by rw [show u unit5 = _ from LinearMap.sub_apply _ _ _,ef,eg,sub_self]
  have up (x : X) (e : w x = 0) :
      peak5 x - peak5 (-x) - hf.oddForm x ≤ rel (u x) := by
    have hn := hm (-x) (by rw [map_neg,e,neg_zero])
    rw [hm x e,hn]
    rcases le_total (f (-x)) (g (-x)) with p|p
    · rw [min_eq_left p,hf.oddForm_apply]
      linarith only [min_le_left (f x) (g x),rel_nonneg (u x)]
    · rw [min_eq_right p]
      have h := le_rel (u x)
      change hg.oddForm x - hf.oddForm x ≤ rel (u x) at h
      rw [hg.oddForm_apply] at h
      linarith only [min_le_right (f x) (g x),h]
  obtain ⟨o,hv,hu⟩ := upper_extend hw ew ef eu up
  obtain ⟨d⟩ := witness o
  apply obstruction d hf hg (fun x k => hm x ((hv x).mp k))
  intro x k
  obtain ⟨p,q⟩ := (o.mem_V x).mp k
  have hu' := (hu x ((hv x).mp q)).1.symm.trans p
  change hg.oddForm x - hf.oddForm x = 0 at hu'
  rw [← hf.oddForm_apply,← hg.oddForm_apply]
  exact (sub_eq_zero.mp hu').symm

end ParLower
namespace Twin.Parallel

theorem sign_pos {m : Twin} {a t : ℝ} (h : m.Parallel a t) (ha : a < 1) : m.u.s = 1 := by
  rcases m.u.sign with hs|hs
  · exact hs
  have f := m.shAp
  have g := m.shAp.sub m.u.sh
  have ef : m.shAp.oddForm unit5 = 2 := by
    have hu := m.L_unit
    rw [Twin.L,LinearMap.sub_apply,m.D_unit,sub_zero] at hu
    exact hu
  have eg : g.oddForm unit5 = 2 := by
    have k := m.u.toGate.b_unit
    rw [Gate.b_apply] at k
    rw [Shallow.oddForm_apply] at ef ⊢
    change m.Ap unit5 - m.u.g unit5 - (m.Ap (-unit5) - m.u.g (-unit5)) = 2
    linarith only [ef,k]
  exfalso
  apply ParLower.no_min h.ne m.v.w_unit f g ef eg
  intro x e
  rw [h.peak_on ha e,Gate.val,hs,neg_one_mul]
  rcases le_total (m.u.g x) 0 with k|k
  · rw [rel_of_nonpos k,min_eq_left (by linarith only [k])]
    ring
  · rw [rel_of_nonneg k,min_eq_right (by linarith only [k])]
    ring

end Twin.Parallel
end MaxFive
end
end

/- ParInteriorBase -/
section
noncomputable section
namespace MaxFive.Twin

abbrev W (m : Twin) := LinearMap.ker m.v.b

structure ParFace (m : Twin) : Prop where
  sign : m.u.s = 1
  peak_on : ∀ {x}, x ∈ m.W → peak5 x = m.Ap x + rel (m.u.g x)
  b_on : ∀ {x}, x ∈ m.W → m.u.b x = m.u.g x - m.u.g (-x)

structure ParBase (m : Twin) (l t r : ℝ) : Prop where
  u : m.u.w = l • m.v.b
  v : m.v.w = r • m.v.b
  d : m.D = -(t • m.v.b)
  pos : 0 < r
  sign : m.u.s = 1

structure ParRange (m : Twin) (l t r : ℝ) : Prop extends m.ParBase l t r where
  lo : 0 < t
  hi : t < r
  lo' : 0 < t-l
  hi' : t-l < r
  zero : ∀ x, m.v.b x = 0 → m.v.g x = 0

structure ParInterior (m : Twin) (l t r : ℝ) : Prop extends m.ParRange l t r where
  ne : l ≠ 0

def Bit (g B : ℝ) := (B = 0 ∧ g < 0) ∨ (B = 1 ∧ 0 < g)

structure Field.AtBit {m : Twin} (F : m.Field m.W) (z : X) (B : ℝ) : Prop where
  good : F.Good z
  bit : Bit (m.u.g z) B
  zero : m.v.g z = 0

variable {m : Twin} {l t r a B : ℝ} {x y z : X}

lemma Bit.cases {g : ℝ} (h : Bit g B) : B = 0 ∨ B = 1 :=
  h.imp And.left And.left

lemma Bit.ne {g : ℝ} (h : Bit g B) : g ≠ 0 :=
  h.elim (fun e => e.2.ne) (fun e => e.2.ne')

lemma Bit.rectify {g : ℝ} (h : Bit g B) (u : ℝ) : relJet g u = B*u := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [relJet_neg h,zero_mul]
  · rw [relJet_pos h,one_mul]

lemma Field.AtBit.mem {F : m.Field m.W} (k : F.AtBit z B) : z ∈ m.W := k.good.mem

namespace ParBase
variable (h : m.ParBase l t r)
include h

lemma uw (x : X) : m.u.w x = l * m.v.b x := by rw [h.u]; rfl
lemma vw (x : X) : m.v.w x = r * m.v.b x := by rw [h.v]; rfl
lemma D (x : X) : m.D x = -(t * m.v.b x) := by rw [h.d]; rfl

lemma delta_u (x : X) : m.u.delta x = l * m.v.b x := by
  have e := h.uw x
  rw [m.u.w_apply,h.sign,one_mul] at e
  exact e

lemma delta_v (x : X) : m.v.delta x = m.v.s * (r * m.v.b x) := by
  rw [← h.vw,m.v.w_apply]
  rcases m.v.sign with hs|hs <;> rw [hs] <;> ring

lemma uw_zero (hx : x ∈ m.W) : m.u.w x = 0 := by
  rw [h.uw,LinearMap.mem_ker.mp hx,mul_zero]

lemma vw_zero (hx : x ∈ m.W) : m.v.w x = 0 := by
  rw [h.vw,LinearMap.mem_ker.mp hx,mul_zero]

lemma pq (hx : x ∈ m.W) : m.p x = 0 ∧ m.q x = 0 :=
  m.kill_pq (h.uw_zero hx) (h.vw_zero hx)

lemma nonneg (hx : x ∈ m.W) : 0 ≤ m.T x ∧ 0 ≤ m.N x := by
  obtain ⟨p,q⟩ := h.pq hx
  rw [Twin.p] at p
  rw [Twin.q] at q
  constructor <;> linarith only [p,q,le_rel (-m.T x),le_rel (-m.N x)]

lemma b_on (hx : x ∈ m.W) : m.u.b x = m.u.g x - m.u.g (-x) := by
  rw [m.u.b_apply,m.u.minus_eq _ (h.uw_zero (m.W.neg_mem hx))]

lemma ap_eq_am (hx : x ∈ m.W) : m.Ap x = m.Am x :=
  sub_eq_zero.mp (by rw [m.sub_eq,h.D,LinearMap.mem_ker.mp hx,mul_zero,neg_zero])

lemma peak_eq (hx : x ∈ m.W) (hv : m.v.g x ≤ 0) :
    peak5 x = m.Ap x + rel (m.u.g x) := by
  rw [m.plus,Gate.val,Gate.val,h.sign,one_mul,rel_of_nonpos hv,
    mul_zero,add_zero,(h.pq hx).1,sub_zero]

lemma face (hv : ∀ x ∈ m.W, m.v.g x ≤ 0) : m.ParFace :=
  ⟨h.sign,fun hx => h.peak_eq hx (hv _ hx),fun hx => h.b_on hx⟩

lemma weak_odd (hx : x ∈ m.W) : m.Ap x - m.Ap (-x) = m.L x := by
  rw [m.L_cross,h.ap_eq_am (m.W.neg_mem hx)]

end ParBase

namespace ParRange
variable (h : m.ParRange l t r)
include h

lemma face : m.ParFace := h.toParBase.face fun x hx => (h.zero x hx).le

lemma peak_on (hx : x ∈ m.W) : peak5 x = m.Ap x + rel (m.u.g x) := h.face.peak_on hx

lemma threshold {g : ℝ} (hb : Bit g B) : 0 < t-l*B ∧ t-l*B < r := by
  rcases hb.cases with e|e
  · rw [e,mul_zero,sub_zero]
    exact ⟨h.lo,h.hi⟩
  · rw [e,mul_one]
    exact ⟨h.lo',h.hi'⟩

lemma at_bit {F : m.Field m.W} (hg : F.Good z) (hb : Bit (m.u.g z) B) : F.AtBit z B :=
  ⟨hg,hb,h.zero z hg.mem⟩

end ParRange

lemma Interior.range (h : m.Interior a t) :
    ∃ r : ℝ, m.ParRange (a*r) (t*r) r := by
  obtain ⟨r,hr,e⟩ := h.strong_ratio h.lt
  have ha : a < 1 := by linarith only [h.lt,h.top]
  have ht : t < 1 := by linarith only [ha,h.top]
  have hta : 0 < t := h.lo.trans_lt h.lt
  have hb : t - a < 1 := by linarith only [ht,h.lo]
  have b : m.ParBase (a*r) (t*r) r :=
    ⟨by rw [h.u,e,smul_smul],e,by rw [h.d,e,smul_smul],hr,h.sign_pos ha⟩
  refine ⟨r,b,mul_pos hta hr,?_,?_,?_,?_⟩
  · exact mul_lt_of_lt_one_left hr ht
  · rw [← sub_mul]
    exact mul_pos (sub_pos.mpr h.lt) hr
  · rw [← sub_mul]
    exact mul_lt_of_lt_one_left hr hb
  · intro x hx
    exact h.strong_zero h.lt (by rw [e,LinearMap.smul_apply,hx,smul_zero])

lemma Interior.normalized (h : m.Interior a t) (ha : 0 < a) :
    ∃ r : ℝ, m.ParInterior (a*r) (t*r) r := by
  obtain ⟨r,k⟩ := h.range
  exact ⟨r,k,(mul_pos ha k.pos).ne'⟩

lemma Border.base (h : m.Border a) (hr : 0 < r) (e : m.v.w = r • m.v.b) :
    m.ParBase (a*r) (a*r) r :=
  ⟨by rw [h.u,e,smul_smul],e,by rw [h.d,e,smul_smul],hr,h.sign_pos h.lt⟩

lemma Border.face (h : m.Border a) (hr : 0 < r) (e : m.v.w = r • m.v.b) :
    m.ParFace :=
  (h.base hr e).face fun _ hx => h.strong_off h.lt ((h.base hr e).vw_zero hx)

end MaxFive.Twin
end
end

/- ParInteriorFlip -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive

lemma PairGate.flip_b (u : PairGate) : u.flip.b = -u.b := by
  apply LinearMap.ext
  intro x
  rw [PairGate.b_apply,u.flip_minus,LinearMap.neg_apply,u.b_apply]
  change -u.g x - -u.minus.g (-x) = _
  ring

namespace Twin
variable {m : Twin} {l t r B C : ℝ} {x : X}

lemma flip_V (m : Twin) : m.flip.oddData.V = m.oddData.V := by
  apply Submodule.ext
  intro x
  rw [m.flip.V_iff_b,m.V_iff_b]
  change (m.u.flip.b x = 0 ∧ m.v.b x = 0) ↔ _
  rw [m.u.flip_b,LinearMap.neg_apply,neg_eq_zero]

lemma flipV_V (m : Twin) : m.flipV.oddData.V = m.oddData.V := by
  apply Submodule.ext
  intro x
  rw [m.flipV.V_iff_b,m.V_iff_b]
  change (m.u.b x = 0 ∧ m.v.flip.b x = 0) ↔ _
  rw [m.v.flip_b,LinearMap.neg_apply,neg_eq_zero]

lemma flip_W (m : Twin) : m.flip.W = m.W := rfl
lemma flipV_W (m : Twin) : m.flipV.W = m.W := by
  change LinearMap.ker m.v.flip.b = _
  rw [m.v.flip_b]
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,LinearMap.neg_apply,neg_eq_zero]
  rfl

lemma flip_Ap (m : Twin) (x : X) : m.flip.Ap x = m.Ap x + m.u.s * m.u.g x := by
  simp only [Ap,flip,PairGate.flip,Gate.flip]
  ring

lemma flipV_Ap (m : Twin) (x : X) : m.flipV.Ap x = m.Ap x + m.v.s * m.v.g x := by
  simp only [Ap,flipV,swap,flip,PairGate.flip,Gate.flip]
  ring

lemma ParFace.flip (h : m.ParFace) : m.flip.ParFace := by
  refine ⟨h.sign,?_,?_⟩
  · intro x hx
    rw [m.flip_Ap,h.peak_on hx,h.sign,one_mul]
    change m.Ap x + rel (m.u.g x) = _ + rel (-m.u.g x)
    linarith only [rel_sub_neg (m.u.g x)]
  · intro x hx
    change m.u.flip.b x = -m.u.g x - -m.u.g (-x)
    rw [m.u.flip_b,LinearMap.neg_apply,h.b_on hx]
    ring

lemma ParBase.flip (h : m.ParBase l t r) : m.flip.ParBase (-l) (t-l) r := by
  refine ⟨?_,h.v,?_,h.pos,h.sign⟩
  · change m.u.flip.w = -l • m.v.b
    rw [m.u.flip_w,h.u]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,neg_mul]
  · change m.flip.D = -((t-l) • m.v.b)
    rw [m.flip_D,h.d,h.u]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.neg_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring

lemma ParBase.flipV (h : m.ParBase l t r) : m.flipV.ParBase (-l) (r-t) r := by
  refine ⟨?_,?_,?_,h.pos,h.sign⟩
  · change m.u.w = -l • m.v.flip.b
    rw [m.v.flip_b,h.u]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,neg_mul,mul_neg,neg_neg]
  · change m.v.flip.w = r • m.v.flip.b
    rw [m.v.flip_b,m.v.flip_w,h.v,smul_neg]
  · change m.flipV.D = -((r-t) • m.v.flip.b)
    rw [m.flipV_D,h.d,h.v,m.v.flip_b,smul_neg,neg_neg,sub_smul]
    abel

lemma ParRange.flip (h : m.ParRange l t r) : m.flip.ParRange (-l) (t-l) r := by
  refine ⟨h.toParBase.flip,h.lo',h.hi',?_,?_,h.zero⟩
  · linarith only [h.lo]
  · linarith only [h.hi]

lemma ParRange.flipV (h : m.ParRange l t r) : m.flipV.ParRange (-l) (r-t) r := by
  refine ⟨h.toParBase.flipV,sub_pos.mpr h.hi,sub_lt_self _ h.lo,?_,?_,?_⟩
  · linarith only [h.hi']
  · linarith only [h.lo']
  intro x hx
  change m.v.flip.b x = 0 at hx
  rw [m.v.flip_b,LinearMap.neg_apply,neg_eq_zero] at hx
  change -m.v.g x = 0
  rw [h.zero _ hx,neg_zero]

lemma ParInterior.flip (h : m.ParInterior l t r) : m.flip.ParInterior (-l) (t-l) r :=
  ⟨h.toParRange.flip,neg_ne_zero.mpr h.ne⟩

lemma ParInterior.flipV (h : m.ParInterior l t r) : m.flipV.ParInterior (-l) (r-t) r :=
  ⟨h.toParRange.flipV,neg_ne_zero.mpr h.ne⟩

lemma Bit.near {g : X → ℝ} (hc : Continuous g) (h : Bit (g x) B) :
    ∀ᶠ z in 𝓝 x, Bit (g z) B := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact (hc.continuousAt.eventually_lt_const h).mono fun _ e => .inl ⟨rfl,e⟩
  exact (hc.continuousAt.eventually_const_lt h).mono fun _ e => .inr ⟨rfl,e⟩

lemma Field.at_pair (F : m.Field m.W) (h : m.ParRange l t r) (S : Finset (Form X))
    (hx : x ∈ m.W) (hb : Bit (m.u.g x) B) (hc : Bit (m.u.g (-x)) C)
    {U : Set X} (he : U ∈ 𝓝[↑m.W] x) :
    ∃ z ∈ U, F.AtBit z B ∧ F.AtBit (-z) C ∧ GeneralPoint m.W S z := by
  let P := {z : X | z ∈ U ∧ Bit (m.u.g z) B ∧ Bit (m.u.g (-z)) C}
  have hp : P ∈ 𝓝[↑m.W] x := by
    exact inter_mem he (inter_mem (mem_nhdsWithin_of_mem_nhds (hb.near m.u.sh.cont))
      (mem_nhdsWithin_of_mem_nhds (Bit.near (m.u.sh.cont.comp continuous_neg) hc)))
  obtain ⟨z,⟨hz,hb,hc⟩,hg,k⟩ := F.exists_good S hx hp
  exact ⟨z,hz,h.at_bit hg hb,h.at_bit hg.neg hc,k⟩

end Twin
end MaxFive
end
end

/- EqualMainBase -/
section
noncomputable section
namespace MaxFive.Twin

/-- Equal displacements after reversing the second gate. -/
structure EqPair (m : Twin) (k l : ℝ) : Prop where
  ne : m.u.w ≠ 0
  opp : m.v.w = -m.u.w
  d : m.D = 0
  ku : 0 ≤ k
  kv : 0 ≤ l
  pos : 0 < k+l
  dec : ∀ x, m.u.w x = k*m.u.b x - l*m.v.b x

variable (m : Twin)

def S (x : X) := m.Ap x + m.u.s * m.u.g x + m.v.s * m.v.g x

def LS : Form X := m.L + m.u.signedB + m.v.signedB

def flipBoth := m.flip.flipV

theorem shS : Shallow m.S :=
  (m.shAp.add (m.u.sh.mul m.u.s)).add (m.v.sh.mul m.v.s)

lemma LS_apply (x : X) : m.LS x = m.L x + m.u.s*m.u.b x + m.v.s*m.v.b x := rfl

lemma flipBoth_w : m.flipBoth.u.w = -m.u.w := m.u.flip_w
lemma flipBoth_w' : m.flipBoth.v.w = -m.v.w := m.v.flip_w
lemma flipBoth_b : m.flipBoth.u.b = -m.u.b := m.u.flip_b
lemma flipBoth_b' : m.flipBoth.v.b = -m.v.b := m.v.flip_b
lemma flipBoth_V : m.flipBoth.oddData.V = m.oddData.V := by rw [flipBoth, flipV_V, flip_V]
lemma flipBoth_Ap (x : X) : m.flipBoth.Ap x = m.S x := by
  rw [flipBoth, flipV_Ap, flip_Ap]
  rfl

lemma flipBoth_S (x : X) : m.flipBoth.S x = m.Ap x := by
  rw [S, flipBoth_Ap, S]
  change _ + m.u.s * -m.u.g x + m.v.s * -m.v.g x = _
  ring

lemma swap_S (x : X) : m.swap.S x = m.S x := by
  simp only [S, Ap, swap]
  ring

namespace EqPair
variable {m} {k l : ℝ} (h : m.EqPair k l) {x : X}
include h

lemma vw (x : X) : m.v.w x = -m.u.w x := LinearMap.congr_fun h.opp x

lemma vzero (hx : m.u.w x = 0) : m.v.w x = 0 := by rw [h.vw, hx, neg_zero]

lemma swap : m.swap.EqPair l k := by
  refine ⟨?_, ?_, by rw [m.swap_D, h.d], h.kv, h.ku, by rw [add_comm]; exact h.pos, ?_⟩
  · change m.v.w ≠ 0
    rw [h.opp, neg_ne_zero]
    exact h.ne
  · change m.u.w = -m.v.w
    rw [h.opp, neg_neg]
  intro x
  change m.v.w x = l*m.v.b x - k*m.u.b x
  rw [h.vw, h.dec, neg_sub]

lemma flip : m.flipBoth.EqPair k l := by
  refine ⟨?_, ?_, ?_, h.ku, h.kv, h.pos, fun x => ?_⟩
  · rw [m.flipBoth_w, neg_ne_zero]
    exact h.ne
  · rw [m.flipBoth_w, m.flipBoth_w', h.opp]
  · rw [flipBoth, flipV_D, flip_D, h.d, zero_add]
    change m.u.w + m.v.w = 0
    rw [h.opp, add_neg_cancel]
  · rw [m.flipBoth_w, m.flipBoth_b, m.flipBoth_b', LinearMap.neg_apply, LinearMap.neg_apply,
      LinearMap.neg_apply, h.dec]
    ring

lemma equalA (x : X) : m.Ap x = m.Am x := by
  rw [← sub_eq_zero, m.sub_eq, h.d]
  rfl

lemma oddA (x : X) : m.Ap x - m.Ap (-x) = m.L x := by
  rw [m.L_cross, ← h.equalA]

lemma oddS (x : X) : m.S x - m.S (-x) = m.LS x := by
  rw [S, S, LS_apply, ← h.oddA, m.u.b_apply, m.v.b_apply, PairGate.minus, PairGate.minus]
  have hw := h.vw x
  simp only [map_neg, PairGate.w_apply] at hw ⊢
  linarith only [hw]

lemma S_minus (x : X) : m.S x = m.Ap x + m.u.s*m.u.minus.g x + m.v.s*m.v.minus.g x := by
  have hw := h.vw x
  simp only [S, PairGate.minus, PairGate.w_apply] at hw ⊢
  linarith only [hw]

lemma balance (x : X) : m.p x + m.q x = m.u.gap x + m.v.gap x := by
  rw [m.balance, h.d, LinearMap.zero_apply, zero_add]

lemma pq (hx : m.u.w x = 0) : m.p x = 0 ∧ m.q x = 0 :=
  m.kill_pq hx (h.vzero hx)

lemma V_le : m.oddData.V ≤ LinearMap.ker m.u.w := by
  intro z hz
  obtain ⟨hu, hv⟩ := (m.V_iff_b _).mp hz
  rw [LinearMap.mem_ker, h.dec, hu, hv, mul_zero, mul_zero, sub_zero]

lemma b_on_both (hx : m.u.w x = 0) :
    m.u.b x = m.u.g x - m.u.g (-x) ∧ m.v.b x = m.v.g x - m.v.g (-x) := by
  rw [m.u.b_apply, m.u.minus_eq _ (by rw [map_neg, hx, neg_zero]),
    m.v.b_apply, m.v.minus_eq _ (by rw [map_neg, h.vzero hx, neg_zero])]
  exact ⟨rfl, rfl⟩

lemma b_on (hx : m.u.w x = 0) : m.u.b x = m.u.g x - m.u.g (-x) :=
  (h.b_on_both hx).1

lemma b_on' (hx : m.u.w x = 0) : m.v.b x = m.v.g x - m.v.g (-x) :=
  (h.b_on_both hx).2

lemma peak_on (hx : m.u.w x = 0) :
    peak5 x = m.Ap x + m.u.s * rel (m.u.g x) + m.v.s * rel (m.v.g x) := by
  rw [m.plus, (h.pq hx).1, sub_zero]
  rfl

end EqPair

theorem Equal.normalize {m : Twin} (h : m.Equal) : ∃ k l, m.flipV.EqPair k l := by
  obtain ⟨k,l,hk,hl,he⟩ := h.decompose_w zero_lt_one
  have hu : m.u.w = m.v.w := by simpa using h.u
  refine ⟨k,l,?_,?_,?_,hk,hl,?_,fun x => ?_⟩
  · change m.u.w ≠ 0
    rw [hu]
    exact h.ne
  · change m.v.flip.w = -m.u.w
    rw [m.v.flip_w, hu]
  · rw [m.flipV_D, h.d, one_smul, neg_add_cancel]
  · by_contra! hn
    have hk' : k = 0 := by linarith only [hk, hl, hn]
    have hl' : l = 0 := by linarith only [hk, hl, hn]
    exact h.ne (by simpa [hk', hl'] using he)
  · change m.u.w x = k*m.u.b x - l*m.v.flip.b x
    rw [hu, he, m.v.flip_b, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end MaxFive.Twin
end
end

/- EqualMainChart -/
section
noncomputable section
namespace MaxFive.Twin

structure EqReg (m : Twin) where
  C : Chart m.oddData
  reg : C.α < 1
  hz : m.u.w C.Z ≠ 0
  r : ℝ
  u : ℝ
  v : ℝ
  hu : 0 ≤ u
  hv : 0 ≤ v
  pos : 0 < u+v
  hw : ∀ c d a b z, m.u.w (C.x c d a b z) = 0 ↔ z = r*d
  ub : ∀ c d a b, m.u.b (C.x c d a b (r*d)) = u*d
  vb : ∀ c d a b, m.v.b (C.x c d a b (r*d)) = v*d

structure EqReg.Good {m : Twin} (R : m.EqReg) : Prop where
  oddA : ∀ x, m.L x = x (R.C.π 2) + x (R.C.π 3)
  oddS : ∀ x, m.LS x = x (R.C.π 0) + x (R.C.π 1)
  pos : ∃ a b, |b| < |a| ∧
    (0 < m.u.g (R.C.x 0 0 a b 0) ∨ 0 < m.v.g (R.C.x 0 0 a b 0))
  neg : ∃ a b, |a| < |b| ∧
    (m.u.g (R.C.x 0 0 a b 0) < 0 ∨ m.v.g (R.C.x 0 0 a b 0) < 0)

end MaxFive.Twin
end
end

/- EqualMainRoof -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqRoof

abbrev Perm := Equiv.Perm (Fin 5)

def pair (π : Perm) (x : X) := max (x (π 0)) (x (π 1))

def outer (π : Perm) (x : X) := x (π 4) + rel (x (π 0) - x (π 4)) + rel (x (π 1) - x (π 4))

def row (π : Perm) (α β c a b : ℝ) :=
  SliceCore.tuple π (2+a) (2-a) b (-b) (c+α*a+β*b)

def dir (π : Perm) (α β a b : ℝ) :=
  SliceCore.tuple π a (-a) b (-b) (α*a+β*b)

def Side (w : Form X) (x : X) (f g : X → ℝ) :=
  (∀ᶠ y in 𝓝 x, 0 < w y → f y = g y) ∨ (∀ᶠ y in 𝓝 x, w y < 0 → f y = g y)

/-- Only the sections on a fixed positive level and at the central level
are needed to propagate the shallow formula to the whole space. -/
structure Data (π : Perm) (w : Form X) (f : X → ℝ) (α β c : ℝ) : Prop where
  ne : w (e5 (π 4)) ≠ 0
  reg : |α| < 1
  sh : Shallow f
  odd : ∀ x, f x - f (-x) = x (π 0) + x (π 1)
  flat : ∀ a b, w (dir π α β a b) = 0
  level : ∀ a b, w (row π α β c a b) = 0
  force : ∀ a b, peak5 (-row π α β c a b) < peak5 (row π α β c a b) →
    Side w (row π α β c a b) peak5 f
  star : ∃ a b, |b| < |a| ∧ |α*a+β*b| < |a| ∧ Side w (dir π α β a b) peak5 f

variable {π : Perm} {w L : Form X} {f g h : X → ℝ} {x : X} {α β c : ℝ}

lemma Side.agree (hf : Side w x f g) (hg : ∀ᶠ y in 𝓝 x, f y = h y) : Side w x g h := by
  rcases hf with hf | hf
  · exact .inl ((hf.and hg).mono fun _ hy hw => (hy.1 hw).symm.trans hy.2)
  exact .inr ((hf.and hg).mono fun _ hy hw => (hy.1 hw).symm.trans hy.2)

lemma Side.positive (hw : w x = 0) {v : X} (hv : w v ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, 0 < w y → f y = g y) :
    ∃ t : ℝ, w (x+t•v) ≠ 0 ∧ ∀ᶠ y in 𝓝 (x+t•v), f y = g y := by
  obtain ⟨s,hs,he⟩ := small_step hg.eventually_nhds (w v • v)
  rw [smul_smul] at he
  have hp : 0 < w (x + (s*w v) • v) := by
    rw [map_add, hw, zero_add, map_smul, smul_eq_mul, mul_assoc]
    exact mul_pos hs (mul_self_pos.mpr hv)
  refine ⟨s*w v,hp.ne',?_⟩
  filter_upwards [he, w.continuous_of_finiteDimensional.continuousAt.eventually_const_lt hp]
    with y hy hy'
  exact hy hy'

lemma Side.move (hf : Side w x f g) (hw : w x = 0) {v : X} (hv : w v ≠ 0) :
    ∃ t : ℝ, w (x+t•v) ≠ 0 ∧ ∀ᶠ y in 𝓝 (x+t•v), f y = g y := by
  rcases hf with hf | hf
  · exact Side.positive hw hv hf
  obtain ⟨t,ht,hg⟩ := Side.positive (w := -w) (v := v) (f := f) (g := g) (x := x)
    (by simp [hw]) (neg_ne_zero.mpr hv) (by simpa only [LinearMap.neg_apply,neg_pos] using hf)
  exact ⟨t,by simpa only [LinearMap.neg_apply, neg_ne_zero] using ht,hg⟩

theorem propagate (hf : Shallow f) (hg : Shallow g)
    (ho : ∀ x, f x - f (-x) = g x - g (-x))
    {v : X} (hv : w v ≠ 0) {x : X} (hx : w x = 0) (hs : Side w x f g)
    (hit : ∀ l : Form X, ∃ z : X, l z = 0 ∧ w z = 0 ∧ Side w z f g) : f = g := by
  have he (y : X) : f (-y) - g (-y) = f y - g y := by linarith only [ho y]
  have hw : w ≠ 0 := by intro h; exact hv (by rw [h]; rfl)
  obtain ⟨a,ha⟩ := (hf.sub hg).ridges_even {w} he (by
    intro l hl hn
    obtain ⟨z,hz,h₀,hh⟩ := hit l
    obtain ⟨u,hu,hu'⟩ := Shallow.exists_ker_witness hl hw (hn w (Finset.mem_singleton_self w))
    obtain ⟨t,_,ht⟩ := hh.move h₀ hu'
    refine ⟨z+t•u,by simp [hz,hu],0,?_⟩
    filter_upwards [ht] with y hy
    simp only [hy, sub_self, LinearMap.zero_apply])
  simp only [Finset.sum_singleton] at ha
  obtain ⟨t,ht,he'⟩ := hs.move hx hv
  have h0 := ha (x+t•v)
  rw [he'.self_of_nhds, sub_self] at h0
  have hw' := (mul_eq_zero.mp h0.symm).resolve_right (abs_ne_zero.mpr ht)
  funext z
  exact sub_eq_zero.mp (by rw [ha, hw', zero_mul])

theorem pair_sh (π : Perm) : Shallow (pair π) := by
  let l : Form X := LinearMap.proj (π 0)
  let p : Form X := LinearMap.proj (π 1)
  convert (Shallow.lin l).add (Shallow.hinge (p-l)) using 1
  funext y
  change max (l y) (p y) = l y + rel (p y-l y)
  rw [rel, ← max_add_add_left, add_zero, add_sub_cancel]

theorem outer_sh (π : Perm) : Shallow (outer π) := by
  let l (i : Fin 5) : Form X := LinearMap.proj (π i)
  exact ((Shallow.lin (l 4)).add (.hinge (l 0-l 4))).add (.hinge (l 1-l 4))

lemma pair_odd (π : Perm) (x : X) : pair π x - pair π (-x) = x (π 0) + x (π 1) := by
  simp only [pair, Pi.neg_apply]
  rcases le_total (x (π 0)) (x (π 1)) with h|h
  · rw [max_eq_right h, max_eq_left (neg_le_neg h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_le_neg h)]; ring

lemma outer_odd (π : Perm) (x : X) : outer π x - outer π (-x) = x (π 0) + x (π 1) := by
  simp only [outer, Pi.neg_apply, neg_sub_neg]
  have hu := rel_sub_neg (x (π 0) - x (π 4))
  have hv := rel_sub_neg (x (π 1) - x (π 4))
  rw [neg_sub] at hu hv
  linarith only [hu,hv]

lemma outer_value (hx : min (x (π 0)) (x (π 1)) ≤ x (π 4)) :
    outer π x = max (pair π x) (x (π 4)) := by
  rw [outer,pair]
  rcases le_total (x (π 0)) (x (π 1)) with ha | ha
  · rw [min_eq_left ha] at hx
    rw [max_eq_right ha, rel_of_nonpos (sub_nonpos.mpr hx), add_zero, rel,
      ← max_add_add_left, add_zero, add_sub_cancel, max_comm]
  rw [min_eq_right ha] at hx
  rw [max_eq_left ha, rel_of_nonpos (sub_nonpos.mpr hx), add_zero, rel,
    ← max_add_add_left, add_zero, add_sub_cancel, max_comm]

lemma row_sum (π : Perm) (α β c a b : ℝ) :
    row π α β c a b = row π α β c 0 0 +
      a • dir π α β 1 0 + b • dir π α β 0 1 := by
  ext i
  obtain ⟨j,rfl⟩ := π.surjective i
  fin_cases j <;> simp [row, dir, SliceCore.tuple] <;> ring

lemma dir_sum (π : Perm) (α β a b : ℝ) :
    dir π α β a b = a • dir π α β 1 0 + b • dir π α β 0 1 := by
  ext i
  obtain ⟨j,rfl⟩ := π.surjective i
  fin_cases j <;> simp [dir,SliceCore.tuple]
  ring

end MaxFive.Twin.EqRoof
end
end

/- EqualMainSide -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqPair
variable {m : Twin} {k l : ℝ} (h : m.EqPair k l) {x : X}
include h

theorem gap_bound (x : X) : m.p x + m.q x ≤ |m.u.w x| := by
  rw [h.balance]
  have h' := m.v.gap_upper x
  rw [h.vw] at h'
  apply (add_le_add (m.u.gap_upper x) h').trans
  rcases le_total (m.u.w x) 0 with ha | ha
  · rw [rel_of_nonpos ha, rel_of_nonneg (neg_nonneg.mpr ha), zero_add, abs_of_nonpos ha]
  · rw [rel_of_nonneg ha, rel_of_nonpos (neg_nonpos.mpr ha), add_zero, abs_of_nonneg ha]

theorem zero_of_off (hw : 0 < m.u.w x) (hg : m.u.gap x = 0) :
    m.p x = 0 ∧ m.q x = 0 ∧ m.v.gap x = 0 := by
  have he := h.balance x
  rw [hg, zero_add] at he
  have h' : m.v.w x < 0 := by rw [h.vw]; exact neg_neg_of_pos hw
  obtain ⟨hp, hq⟩ := m.both_zero (he.trans_le (m.v.gap_le_zero h'.le))
  exact ⟨hp, hq, by rw [← he, hp, hq, add_zero]⟩

theorem peak_of_off (hw : 0 < m.u.w x) (hg : m.u.gap x = 0) : peak5 x = m.Ap x := by
  obtain ⟨hp, _, hv⟩ := h.zero_of_off hw hg
  have hu := (m.u.off_of_gap x hw.ne' hg).1
  have hn := (m.v.off_of_gap x (by rw [h.vw]; exact neg_ne_zero.mpr hw.ne') hv).1
  rw [m.plus, hp, Gate.val, Gate.val, rel_of_nonpos hu, rel_of_nonpos hn,
    mul_zero, mul_zero, add_zero, add_zero, sub_zero]

theorem u_neg_side (hx : m.u.w x = 0) (hn : m.u.g x < 0) :
    ∀ᶠ y in 𝓝 x, 0 < m.u.w y → peak5 y = m.Ap y := by
  filter_upwards [m.u.stable_near x hx] with y hy
  exact fun hw => h.peak_of_off hw (hy.2 hn)

theorem v_neg_side (hx : m.u.w x = 0) (hn : m.v.g x < 0) :
    ∀ᶠ y in 𝓝 x, m.u.w y < 0 → peak5 y = m.Ap y := by
  filter_upwards [h.swap.u_neg_side (h.vzero hx) hn] with y hy
  intro hw
  have he : 0 < m.v.w y := by rw [h.vw]; exact neg_pos.mpr hw
  rw [hy he]
  simp only [Ap, Twin.swap]
  ring

theorem u_pos_side (hx : m.u.w x = 0) (hp : 0 < m.u.g x) :
    ∀ᶠ y in 𝓝 x, m.u.w y < 0 → peak5 y = m.S y := by
  have hw : m.flipBoth.u.w x = 0 := by rw [m.flipBoth_w, LinearMap.neg_apply, hx, neg_zero]
  filter_upwards [h.flip.u_neg_side hw (neg_neg_of_pos hp)] with y hy
  rw [m.flipBoth_w, LinearMap.neg_apply, neg_pos, m.flipBoth_Ap] at hy
  exact hy

theorem v_pos_side (hx : m.u.w x = 0) (hp : 0 < m.v.g x) :
    ∀ᶠ y in 𝓝 x, 0 < m.u.w y → peak5 y = m.S y := by
  have hw : m.flipBoth.u.w x = 0 := by rw [m.flipBoth_w, LinearMap.neg_apply, hx, neg_zero]
  filter_upwards [h.flip.v_neg_side hw (neg_neg_of_pos hp)] with y hy
  rw [m.flipBoth_w, LinearMap.neg_apply, neg_neg_iff_pos, m.flipBoth_Ap] at hy
  exact hy

theorem pos_side (hx : m.u.w x = 0) (hp : 0 < m.u.g x ∨ 0 < m.v.g x) :
    (∀ᶠ y in 𝓝 x, 0 < m.u.w y → peak5 y = m.S y) ∨
    (∀ᶠ y in 𝓝 x, m.u.w y < 0 → peak5 y = m.S y) :=
  hp.elim (fun hu => .inr (h.u_pos_side hx hu)) (fun hv => .inl (h.v_pos_side hx hv))

theorem neg_side (hx : m.u.w x = 0) (hn : m.u.g x < 0 ∨ m.v.g x < 0) :
    (∀ᶠ y in 𝓝 x, 0 < m.u.w y → peak5 y = m.Ap y) ∨
    (∀ᶠ y in 𝓝 x, m.u.w y < 0 → peak5 y = m.Ap y) :=
  hn.elim (fun hu => .inl (h.u_neg_side hx hu)) (fun hv => .inr (h.v_neg_side hx hv))

theorem same_sign (hx : m.u.w x = 0) :
    (0 < m.u.g x → 0 ≤ m.v.g x) ∧ (m.u.g x < 0 → m.v.g x ≤ 0) := by
  obtain ⟨y,hy⟩ := exists_one h.ne
  constructor
  · intro hu
    by_contra! hv
    obtain ⟨t,ht,ha,hb⟩ := m.stable_pair hx (h.vzero hx) (-y)
    have e := h.balance (x + t • -y)
    rw [ha.1 hu, hb.2 hv, map_add, hx, map_smul, smul_eq_mul, map_neg, hy] at e
    linarith only [e, ht, m.p_nonneg (x + t • -y), m.q_nonneg (x + t • -y)]
  intro hu
  by_contra! hv
  obtain ⟨t,ht,ha,hb⟩ := m.stable_pair hx (h.vzero hx) y
  have e := h.balance (x + t • y)
  rw [ha.2 hu, hb.1 hv, h.vw, map_add, hx, map_smul, smul_eq_mul, hy] at e
  linarith only [e, ht, m.p_nonneg (x + t • y), m.q_nonneg (x + t • y)]

theorem peak_nonpos (hx : m.u.w x = 0) (hu : m.u.g x ≤ 0) (hv : m.v.g x ≤ 0) :
    peak5 x = m.Ap x := by
  rw [h.peak_on hx, rel_of_nonpos hu, rel_of_nonpos hv, mul_zero, mul_zero, add_zero, add_zero]

theorem peak_nonneg (hx : m.u.w x = 0) (hu : 0 ≤ m.u.g x) (hv : 0 ≤ m.v.g x) :
    peak5 x = m.S x := by
  rw [h.peak_on hx, rel_of_nonneg hu, rel_of_nonneg hv]
  rfl

theorem peak_pos (hx : m.u.w x = 0) (hp : 0 < m.u.g x ∨ 0 < m.v.g x) :
    peak5 x = m.S x := by
  rcases hp with hu | hv
  · exact h.peak_nonneg hx hu.le ((h.same_sign hx).1 hu)
  exact h.peak_nonneg hx ((h.swap.same_sign (h.vzero hx)).1 hv) hv.le

theorem peak_neg (hx : m.u.w x = 0) (hn : m.u.g x < 0 ∨ m.v.g x < 0) :
    peak5 x = m.Ap x := by
  rcases hn with hu | hv
  · exact h.peak_nonpos hx hu.le ((h.same_sign hx).2 hu)
  exact h.peak_nonpos hx ((h.swap.same_sign (h.vzero hx)).2 hv) hv.le

theorem force_pos (hx : m.u.w x = 0) (hu : 0 ≤ m.u.b x) (hv : 0 ≤ m.v.b x)
    (hf : peak5 x - peak5 (-x) ≠ m.L x) : 0 < m.u.g x ∨ 0 < m.v.g x := by
  by_contra! hn
  rw [h.b_on hx] at hu
  rw [h.b_on' hx] at hv
  have hx' : m.u.w (-x) = 0 := by rw [map_neg, hx, neg_zero]
  apply hf
  rw [h.peak_nonpos hx hn.1 hn.2,
    h.peak_nonpos hx' (by linarith only [hu, hn.1]) (by linarith only [hv, hn.2]), h.oddA]

theorem force_neg (hx : m.u.w x = 0) (hu : 0 ≤ m.u.b x) (hv : 0 ≤ m.v.b x)
    (hf : peak5 x - peak5 (-x) ≠ m.LS x) : m.u.g (-x) < 0 ∨ m.v.g (-x) < 0 := by
  by_contra! hp
  rw [h.b_on hx] at hu
  rw [h.b_on' hx] at hv
  have hx' : m.u.w (-x) = 0 := by rw [map_neg, hx, neg_zero]
  apply hf
  rw [h.peak_nonneg hx (by linarith only [hu, hp.1]) (by linarith only [hv, hp.2]),
    h.peak_nonneg hx' hp.1 hp.2, h.oddS]

end MaxFive.Twin.EqPair
end
end

/- EqualMainOrient -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {k l : ℝ}

def flippedChart (C : Chart m.oddData) : Chart m.flipBoth.oddData where
  π := C.π
  α := C.α
  β := C.β
  beta_nonneg := C.beta_nonneg
  beta_le_alpha := C.beta_le_alpha
  sum_le := C.sum_le
  mem x := by rw [m.flipBoth_V]; exact C.mem x

def dupChart (C : Chart m.oddData) (ha : C.α = 1) : Chart m.oddData where
  π := (Equiv.swap 0 4).trans C.π
  α := C.α
  β := C.β
  beta_nonneg := C.beta_nonneg
  beta_le_alpha := C.beta_le_alpha
  sum_le := C.sum_le
  mem x := by
    change x ∈ m.oddData.V ↔ ∃ c s t : ℝ, x (C.π 4) = c+s ∧ x (C.π 1) = c-s ∧
      x (C.π 2) = c+t ∧ x (C.π 3) = c-t ∧ x (C.π 0) = c+C.α*s+C.β*t
    simp only [C.mem x, C.beta_zero ha, ha, zero_mul, one_mul, add_zero]
    constructor <;> rintro ⟨c,s,t,h₁,h₂,h₃,h₄,h₅⟩ <;> exact ⟨c,s,t,h₅,h₂,h₃,h₄,h₁⟩

theorem dupChart_zero (C : Chart m.oddData) (ha : C.α = 1) (hz : m.u.w C.A = 0) :
    m.u.w (dupChart C ha).Z = 0 := by
  have he : (2 : ℝ) • (dupChart C ha).Z = C.A := by
    apply C.ext <;> simp [dupChart,Chart.Z,Chart.A,Chart.x,Chart.y,Chart.raw,Equiv.swap_apply_def]
  rw [← he, map_smul, smul_eq_mul] at hz
  linarith only [hz]

private lemma flipped_x (C : Chart m.oddData) (c d a b z : ℝ) :
    (flippedChart C).x c d a b z = C.x c d a b z := rfl

private lemma flipped_Z (C : Chart m.oddData) : (flippedChart C).Z = C.Z := rfl

private theorem regular_reverse (C : Chart m.oddData) (ha : C.α < 1) (hz : m.u.w C.Z ≠ 0)
    (r u v : ℝ) (su : u ≤ 0) (sv : v ≤ 0) (hp : 0 < -u + -v)
    (hw : ∀ c d a b z, m.u.w (C.x c d a b z) = 0 ↔ z = r*d)
    (hu : ∀ c d a b, m.u.b (C.x c d a b (r*d)) = u*d)
    (hv : ∀ c d a b, m.v.b (C.x c d a b (r*d)) = v*d) :
    Nonempty m.flipBoth.EqReg := by
  refine ⟨⟨flippedChart C,ha,?_,r,-u,-v,neg_nonneg.mpr su,neg_nonneg.mpr sv,hp,
    ?_,?_,?_⟩⟩
  · rw [flipped_Z, m.flipBoth_w, LinearMap.neg_apply]
    exact neg_ne_zero.mpr hz
  · intro c d a b z
    rw [flipped_x, m.flipBoth_w, LinearMap.neg_apply, neg_eq_zero]
    exact hw c d a b z
  · intro c d a b
    rw [flipped_x, m.flipBoth_b, LinearMap.neg_apply, neg_mul]
    exact congrArg Neg.neg (hu c d a b)
  · intro c d a b
    rw [flipped_x, m.flipBoth_b', LinearMap.neg_apply, neg_mul]
    exact congrArg Neg.neg (hv c d a b)

namespace EqPair
variable (h : m.EqPair k l)
include h

private theorem slope_sign {u v : ℝ} (he : k*u = l*v) :
    (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0) := by
  have he' : (k+l)*(u*v) = l*v^2 + k*u^2 := by
    linear_combination (v-u) * he
  have hp : 0 ≤ (k+l)*(u*v) := by
    rw [he']
    exact add_nonneg (mul_nonneg h.kv (sq_nonneg _)) (mul_nonneg h.ku (sq_nonneg _))
  exact mul_nonneg_iff.mp (nonneg_of_mul_nonneg_right hp h.pos)

theorem regular (C : Chart m.oddData) (ha : C.α < 1) (hz : m.u.w C.Z ≠ 0) :
    Nonempty m.EqReg ∨ Nonempty m.flipBoth.EqReg := by
  let r := -m.u.w C.D / m.u.w C.Z
  let x := C.x 0 1 0 0 (r*1)
  let u := m.u.b x
  let v := m.v.b x
  have hw (c d a b z : ℝ) : m.u.w (C.x c d a b z) = 0 ↔ z = r*d := by
    have hv : m.u.w (C.x c 0 a b 0) = 0 := h.V_le (C.x_kernel c a b)
    have he : r * m.u.w C.Z = -m.u.w C.D := div_mul_cancel₀ _ hz
    rw [C.x_decomp, map_add, map_add, hv, zero_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    constructor
    · intro ht
      apply mul_right_cancel₀ hz
      linear_combination ht - d * he
    · intro ht
      rw [ht]
      linear_combination d * he
  have hb (L : Form X) (hL : ∀ y ∈ m.oddData.V, L y = 0) (c d a b : ℝ) :
      L (C.x c d a b (r*d)) = L x*d := by
    rw [C.x_decomp, map_add, map_add, hL _ (C.x_kernel c a b)]
    simp only [x, C.x_decomp 0 1 0 0 (r*1), map_add, map_smul, smul_eq_mul,
      hL _ (C.x_kernel 0 0 0)]
    ring
  have hu := hb m.u.b (fun y hy => ((m.V_iff_b y).mp hy).1)
  have hv := hb m.v.b (fun y hy => ((m.V_iff_b y).mp hy).2)
  have hx : m.u.w x = 0 := (hw _ _ _ _ _).mpr rfl
  have he : k*u = l*v := sub_eq_zero.mp ((h.dec x).symm.trans hx)
  have hn : ¬ (u = 0 ∧ v = 0) := by
    intro he
    have hg := (C.x_mem 0 1 0 0 (r*1)).mp ((m.V_iff_b x).mpr he)
    exact one_ne_zero hg.1
  rcases h.slope_sign he with hs | hs
  · have hp : 0 < u+v := by
      by_contra! h'
      apply hn
      constructor <;> linarith only [hs.1, hs.2, h']
    exact .inl ⟨⟨C,ha,hz,r,u,v,hs.1,hs.2,hp,hw,hu,hv⟩⟩
  have hp : 0 < -u + -v := by
    by_contra! h'
    apply hn
    constructor <;> linarith only [hs.1, hs.2, h']
  exact .inr (regular_reverse C ha hz r u v hs.1 hs.2 hp hw hu hv)

end EqPair
open EqRoof

def pairSwap (π : Perm) : Perm :=
  ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans π

private lemma strict_spare {α β a b : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hl : α+β ≤ 1) (hr : α < 1) (ht : |b| < |a|) : |α*a+β*b| < |a| := by
  have hp := (abs_nonneg b).trans_lt ht
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases lt_or_eq_of_le hb with h|h
  · linarith only [mul_lt_mul_of_pos_left ht h, mul_le_mul_of_nonneg_right hl hp.le]
  rw [← h, zero_mul, add_zero]
  exact mul_lt_of_lt_one_left hp hr

namespace EqReg
variable (R : m.EqReg)

lemma spare_ne : m.u.w (e5 (R.C.π 4)) ≠ 0 := by
  have he : e5 (R.C.π 4) = R.C.Z := by
    apply R.C.ext <;> simp [e5,Chart.Z,Chart.x,Chart.raw]
  rw [he]
  exact R.hz

lemma left_dir (a b : ℝ) : dir R.C.π R.C.α R.C.β a b = R.C.x 0 0 a b 0 := by
  apply R.C.ext <;> simp [dir,SliceCore.tuple,Chart.x,Chart.raw]

lemma left_row (a b : ℝ) : row R.C.π R.C.α R.C.β (1+R.r) a b = R.C.x 1 1 a b R.r := by
  apply R.C.ext <;> simp [row,SliceCore.tuple,Chart.x,Chart.raw] <;> ring

lemma right_dir (a b : ℝ) :
    dir (pairSwap R.C.π) R.C.β R.C.α a b = R.C.x 0 0 b a 0 := by
  apply R.C.ext <;> simp [dir,SliceCore.tuple,pairSwap,Chart.x,Chart.raw,Equiv.swap_apply_def]
  ring

lemma right_row (a b : ℝ) :
    row (pairSwap R.C.π) R.C.β R.C.α (1-R.r) a b = R.C.x 1 (-1) b a (-R.r) := by
  apply R.C.ext <;> simp [row,SliceCore.tuple,pairSwap,Chart.x,Chart.raw,Equiv.swap_apply_def] <;> ring

lemma pos_row (h : m.EqPair k l) (g : R.Good) (a b : ℝ)
    (hf : peak5 (-R.C.x 1 1 a b R.r) < peak5 (R.C.x 1 1 a b R.r)) :
    Side m.u.w (R.C.x 1 1 a b R.r) peak5 m.S := by
  have hx := (R.hw 1 1 a b R.r).mpr (by ring)
  have hu : 0 ≤ m.u.b (R.C.x 1 1 a b R.r) := by
    have e := R.ub 1 1 a b
    rw [mul_one,mul_one] at e
    exact R.hu.trans_eq e.symm
  have hv : 0 ≤ m.v.b (R.C.x 1 1 a b R.r) := by
    have e := R.vb 1 1 a b
    rw [mul_one,mul_one] at e
    exact R.hv.trans_eq e.symm
  apply h.pos_side hx
  apply h.force_pos hx hu hv
  rw [g.oddA, R.C.x2, R.C.x3]
  linarith only [hf]

lemma neg_row (h : m.EqPair k l) (g : R.Good) (a b : ℝ)
    (hf : peak5 (-R.C.x 1 (-1) b a (-R.r)) < peak5 (R.C.x 1 (-1) b a (-R.r))) :
    Side m.u.w (R.C.x 1 (-1) b a (-R.r)) peak5 m.Ap := by
  let x := R.C.x 1 (-1) b a (-R.r)
  have hx : m.u.w x = 0 := (R.hw 1 (-1) b a (-R.r)).mpr (by ring)
  have hx' : m.u.w (-x) = 0 := by rw [map_neg,hx,neg_zero]
  have hu : 0 ≤ m.u.b (-x) := by
    have e := R.ub 1 (-1) b a
    rw [mul_neg_one,mul_neg_one] at e
    rw [map_neg,neg_nonneg]
    exact e.trans_le (neg_nonpos.mpr R.hu)
  have hv : 0 ≤ m.v.b (-x) := by
    have e := R.vb 1 (-1) b a
    rw [mul_neg_one,mul_neg_one] at e
    rw [map_neg,neg_nonneg]
    exact e.trans_le (neg_nonpos.mpr R.hv)
  have he : peak5 (-x) - peak5 (- -x) ≠ m.LS (-x) := by
    rw [neg_neg, map_neg, g.oddS]
    unfold x
    rw [R.C.x0, R.C.x1]
    linarith only [hf]
  have hn := h.force_neg hx' hu hv he
  rw [neg_neg] at hn
  exact h.neg_side hx hn

theorem left_data (h : m.EqPair k l) (g : R.Good) :
    Data R.C.π m.u.w m.S R.C.α R.C.β (1+R.r) := by
  refine ⟨R.spare_ne, ?_, m.shS, fun x => (h.oddS x).trans (g.oddS x), ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg R.C.alpha_nonneg]
    exact R.reg
  · intro a b
    rw [R.left_dir]
    exact h.V_le (R.C.x_kernel 0 a b)
  · intro a b
    rw [R.left_row, R.hw, mul_one]
  · intro a b
    rw [R.left_row]
    exact R.pos_row h g a b
  obtain ⟨a,b,hb,hp⟩ := g.pos
  refine ⟨a,b,hb,strict_spare R.C.alpha_nonneg R.C.beta_nonneg R.C.sum_le R.reg hb,?_⟩
  rw [R.left_dir]
  exact h.pos_side (h.V_le (R.C.x_kernel 0 a b)) hp

theorem right_data (h : m.EqPair k l) (g : R.Good) :
    Data (pairSwap R.C.π) m.u.w m.Ap R.C.β R.C.α (1-R.r) := by
  have hr := R.C.beta_le_alpha.trans_lt R.reg
  refine ⟨R.spare_ne, ?_, m.shAp, fun x => (h.oddA x).trans (g.oddA x), ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg R.C.beta_nonneg]
    exact hr
  · intro a b
    rw [R.right_dir]
    exact h.V_le (R.C.x_kernel 0 b a)
  · intro a b
    rw [R.right_row, R.hw, mul_neg_one]
  · intro a b
    rw [R.right_row]
    exact R.neg_row h g a b
  obtain ⟨b,a,hb,hp⟩ := g.neg
  refine ⟨a,b,hb,strict_spare R.C.beta_nonneg R.C.alpha_nonneg
    (by rw [add_comm]; exact R.C.sum_le) hr hb,?_⟩
  rw [R.right_dir]
  exact h.neg_side (h.V_le (R.C.x_kernel 0 b a)) hp

theorem some_positive (g : R.Good) : m.u.s = 1 ∨ m.v.s = 1 := by
  by_contra! hn
  have he := m.LS_apply (R.C.x 1 1 0 0 (R.r*1))
  rw [g.oddA, g.oddS, R.C.x0, R.C.x1, R.C.x2, R.C.x3, R.ub, R.vb,
    m.u.sign.resolve_left hn.1, m.v.sign.resolve_left hn.2] at he
  linarith only [he, R.pos]

end EqReg

end MaxFive.Twin
end
end

/- EqualMainHit -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqRoof
variable {π : Perm} {w : Form X} {f g : X → ℝ} {x : X} {α β c : ℝ}

def Middle (π : Perm) (x : X) : Prop :=
  max (x (π 2)) (x (π 3)) < pair π x ∧
  min (x (π 0)) (x (π 1)) < x (π 4) ∧ x (π 4) < pair π x

lemma pair_cont (π : Perm) : Continuous (pair π) :=
  (continuous_apply _).max (continuous_apply _)

lemma near_top (hp : max (x (π 2)) (x (π 3)) < pair π x) :
    ∀ᶠ y in 𝓝 x, peak5 y = max (pair π y) (y (π 4)) := by
  filter_upwards [((continuous_apply (π 2)).max (continuous_apply (π 3))).continuousAt.eventually_lt
    (pair_cont π).continuousAt hp] with y hy
  rw [SliceCore.peak_perm π]
  change max (max (pair π y) (max (y (π 2)) (y (π 3)))) (y (π 4)) = _
  rw [max_eq_left hy.le]

lemma near_pair (hp : max (x (π 2)) (x (π 3)) < pair π x) (hq : x (π 4) < pair π x) :
    ∀ᶠ y in 𝓝 x, peak5 y = pair π y := by
  filter_upwards [near_top hp, (continuous_apply (π 4)).continuousAt.eventually_lt
    (pair_cont π).continuousAt hq] with y hy hy'
  exact hy.trans (max_eq_left hy'.le)

lemma near_outer (hp : max (x (π 2)) (x (π 3)) < pair π x)
    (hq : min (x (π 0)) (x (π 1)) < x (π 4)) :
    ∀ᶠ y in 𝓝 x, peak5 y = outer π y := by
  filter_upwards [near_top hp,
    ((continuous_apply (π 0)).min (continuous_apply (π 1))).continuousAt.eventually_lt
      (continuous_apply (π 4)).continuousAt hq] with y hy hy'
  exact hy.trans (outer_value hy'.le).symm

lemma min_neg (a : ℝ) : min a (-a) = -|a| := by
  rcases le_total 0 a with h|h
  · rw [min_eq_right (by linarith),abs_of_nonneg h]
  rw [min_eq_left (by linarith),abs_of_nonpos h,neg_neg]

lemma dir_middle {a b : ℝ} (hb : |b| < |a|) (hc : |α*a+β*b| < |a|) :
    Middle π (dir π α β a b) := by
  simp only [Middle,pair,dir,SliceCore.tuple,Equiv.symm_apply_apply]
  change max b (-b) < max a (-a) ∧ min a (-a) < α*a+β*b ∧ α*a+β*b < max a (-a)
  rw [← abs_eq_max_neg, ← abs_eq_max_neg, min_neg]
  exact ⟨hb, abs_lt.mp hc⟩

lemma row_pair (π : Perm) (α β c a b : ℝ) :
    pair π (row π α β c a b) = 2 + |a| := by
  simp only [pair,row,SliceCore.tuple,Equiv.symm_apply_apply]
  change max (2+a) (2-a) = 2 + |a|
  rw [sub_eq_add_neg, max_add_add_left, abs_eq_max_neg]

lemma row_min (π : Perm) (α β c a b : ℝ) :
    min (row π α β c a b (π 0)) (row π α β c a b (π 1)) = 2 - |a| := by
  simp only [row,SliceCore.tuple,Equiv.symm_apply_apply]
  change min (2+a) (2-a) = 2 - |a|
  rw [sub_eq_add_neg, min_add_add_left, min_neg, sub_eq_add_neg]

lemma row_other (π : Perm) (α β c a b : ℝ) :
    max (row π α β c a b (π 2)) (row π α β c a b (π 3)) = |b| := by
  simp only [row,SliceCore.tuple,Equiv.symm_apply_apply]
  exact abs_eq_max_neg.symm

lemma row_spare (π : Perm) (α β c a b : ℝ) :
    row π α β c a b (π 4) = c+α*a+β*b := by simp [row, SliceCore.tuple]

lemma row_wins {a b : ℝ} (hb : |b| < 2+|a|) (hd : -(c+α*a+β*b) < 2+|a|) :
    peak5 (-row π α β c a b) < peak5 (row π α β c a b) := by
  have he : 2 + |a| ≤ peak5 (row π α β c a b) := by
    rw [← row_pair π α β c a b]
    exact max_le (peak5_ge _ _) (peak5_ge _ _)
  apply lt_of_lt_of_le _ he
  rw [SliceCore.peak_perm π]
  simp only [row, SliceCore.tuple, Pi.neg_apply, Equiv.symm_apply_apply]
  change max (max (max (-(2+a)) (-(2-a))) (max (-b) (- -b))) (-(c+α*a+β*b)) < 2+|a|
  rw [← abs_eq_max_neg, abs_neg]
  refine max_lt (max_lt (max_lt ?_ ?_) hb) hd
  · linarith only [neg_le_abs a]
  · linarith only [le_abs_self a]

namespace Data
variable (R : Data π w f α β c)
include R

lemma base_pos (hc : 0 ≤ c) (a : ℝ) : Side w (row π α β c a 0) peak5 f := by
  apply R.force
  have ha : |α*a| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) R.reg.le
  refine row_wins (by rw [abs_zero]; linarith only [abs_nonneg a]) ?_
  rw [mul_zero]
  linarith only [neg_le_abs (α*a), ha, hc]

lemma far (b : ℝ) : ∃ a, Middle π (row π α β c a b) ∧ Side w (row π α β c a b) peak5 f := by
  let d := c + β*b
  let a := (4+|d|+|b|)/(1-|α|)
  have hu : 0 < 1-|α| := sub_pos.mpr R.reg
  have hp : 0 < a := by unfold a; positivity
  have ht : a * (1-|α|) = 4+|d|+|b| := div_mul_cancel₀ _ hu.ne'
  have hs : |α*a| = |α| * a := by rw [abs_mul,abs_of_pos hp]
  have hb : |b| < 2+|a| := by
    rw [abs_of_pos hp]
    linarith only [ht, hs, abs_nonneg d, abs_nonneg (α*a)]
  have hh : 2 - |a| < c+α*a+β*b := by
    rw [abs_of_pos hp, add_right_comm]
    change 2-a < d+α*a
    linarith only [ht,hs,neg_le_abs d,neg_le_abs (α*a),abs_nonneg b]
  have hl : c+α*a+β*b < 2+|a| := by
    rw [abs_of_pos hp, add_right_comm]
    change d+α*a < 2+a
    linarith only [ht,hs,le_abs_self d,le_abs_self (α*a),abs_nonneg b]
  refine ⟨a, ?_, R.force a b (row_wins hb (by linarith only [hh]))⟩
  rw [Middle,row_other,row_pair,row_min,row_spare]
  exact ⟨hb,hh,hl⟩

theorem extend (sg : Shallow g) (og : ∀ x, g x - g (-x) = x (π 0) + x (π 1))
    (base : ∀ a, Side w (row π α β c a 0) f g)
    (mid : ∀ x, Middle π x → ∀ᶠ y in 𝓝 x, peak5 y = g y) :
    f = g := by
  apply propagate R.sh sg (fun x => (R.odd x).trans (og x).symm) R.ne (R.level 0 0) (base 0)
  intro L
  by_cases ha : L (dir π α β 1 0) = 0
  · by_cases hb : L (dir π α β 0 1) = 0
    · obtain ⟨a,b,hb',hc,hs⟩ := R.star
      refine ⟨_, ?_, R.flat a b, hs.agree (mid _ (dir_middle hb' hc))⟩
      rw [dir_sum]
      simp only [map_add, map_smul, ha, hb, smul_zero, add_zero]
    let b := -L (row π α β c 0 0) / L (dir π α β 0 1)
    obtain ⟨a,hm,hf⟩ := R.far b
    refine ⟨_, ?_, R.level a b, hf.agree (mid _ hm)⟩
    rw [row_sum]
    simp only [b, map_add, map_smul, ha, mul_zero, add_zero, smul_eq_mul,
      div_mul_cancel₀ _ hb, add_neg_cancel]
  let a := -L (row π α β c 0 0) / L (dir π α β 1 0)
  refine ⟨_, ?_, R.level a 0, base a⟩
  rw [row_sum]
  simp only [a, map_add, map_smul, zero_smul, add_zero, smul_eq_mul,
    div_mul_cancel₀ _ ha, add_neg_cancel]

lemma lower_pair (hc : 0 ≤ c) (a : ℝ) (ha : c + α*a < 2+|a|) :
    Side w (row π α β c a 0) f (pair π) := by
  refine (R.base_pos hc a).agree (near_pair ?_ ?_)
  · rw [row_other, row_pair, abs_zero]
    linarith only [abs_nonneg a]
  rw [row_spare, row_pair, mul_zero, add_zero]
  exact ha

lemma upper_outer (hc : 0 ≤ c) (a : ℝ) (ha : 2-|a| < c + α*a) :
    Side w (row π α β c a 0) f (outer π) := by
  refine (R.base_pos hc a).agree (near_outer ?_ ?_)
  · rw [row_other, row_pair, abs_zero]
    linarith only [abs_nonneg a]
  rw [row_min, row_spare, mul_zero, add_zero]
  exact ha

lemma pair_all (hc : 0 ≤ c) (hl : c ≤ 2)
    (h0 : Side w (row π α β c 0 0) f (pair π)) : f = pair π := by
  apply R.extend (pair_sh π) (pair_odd π) _ (fun _ h => near_pair h.1 h.2.2)
  intro a
  by_cases ha : a = 0
  · rwa [ha]
  have he : |α*a| < |a| := by
    rw [abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr ha) R.reg
  exact R.lower_pair hc a (add_lt_add_of_le_of_lt hl ((le_abs_self _).trans_lt he))

lemma outer_all (hl : 2 ≤ c) (h0 : Side w (row π α β c 0 0) f (outer π)) :
    f = outer π := by
  apply R.extend (outer_sh π) (outer_odd π) _ (fun _ h => near_outer h.1 h.2.1)
  intro a
  by_cases ha : a = 0
  · rwa [ha]
  have he : |α*a| < |a| := by
    rw [abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr ha) R.reg
  exact R.upper_outer (by linarith) a (by linarith only [neg_le_abs (α*a), he, hl])

end Data

def three (π : Perm) (x : X) := max (pair π x) (x (π 4))

lemma three_impossible (π : Perm) (hf : Shallow (three π)) : False := by
  obtain ⟨p,hp⟩ := hf.odd
  have h₁ := hp (e5 (π 0))
  have h₂ := hp (e5 (π 1))
  have h₃ := hp (e5 (π 0) + e5 (π 1))
  norm_num [three,pair,e5,Pi.single_apply,π.injective.eq_iff] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

def height (π : Perm) (α : ℝ) (x : X) :=
  (x (π 0) + x (π 1))/2 + α*((x (π 0) - x (π 1))/2)

lemma height_bounds (π : Perm) (ha : |α| < 1) (x : X) :
    min (x (π 0)) (x (π 1)) ≤ height π α x ∧ height π α x ≤ pair π x := by
  obtain ⟨hn,hp⟩ := abs_lt.mp ha
  rw [pair,height]
  rcases le_total (x (π 0)) (x (π 1)) with h|h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr h)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr h)]
  rw [min_eq_right h, max_eq_left h]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr h)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr h)]

namespace Data
variable (R : Data π w f α β 2)
include R

lemma center_three : Side w (row π α β 2 0 0) f (three π) := by
  refine (R.base_pos (by norm_num) 0).agree (near_top ?_)
  rw [row_other, row_pair, abs_zero]
  norm_num

/-- A transverse perturbation preserving the three tied labels would put
a full triple tie in the open region of agreement with a shallow function. -/
lemma triple_zero (y : X) (hu : y (π 0) = y (π 1)) (hv : y (π 0) = y (π 4)) :
    w y = 0 := by
  by_contra hn
  obtain ⟨t,_,he⟩ := R.center_three.move (R.level 0 0) hn
  let z := row π α β 2 0 0 + t • y
  have ha : z (π 0) = z (π 1) := by simp [z,row,SliceCore.tuple,hu]
  have hb : z (π 0) = z (π 4) := by simp [z,row,SliceCore.tuple,hv]
  let p (i : Fin 5) : Form X := LinearMap.proj (π i)
  have hj : Jet (three π) z (three π) := by
    exact ((Jet.lin (p 0)).max_eq (Jet.lin (p 1)) ha).max_eq (Jet.lin (p 4))
      (by change max (z (π 0)) (z (π 1)) = z (π 4); rw [← ha,max_self,hb])
  exact three_impossible π (R.sh.of_jet (hj.congr (EventuallyEq.symm he)))

lemma center_weight (x : X) :
    w x = w (e5 (π 4)) * (x (π 4) - height π α x) := by
  let a := (x (π 0)-x (π 1))/2
  let b := x (π 4)-height π α x
  let y := x-a • dir π α β 1 0-b • e5 (π 4)
  have hz : w y = 0 := by
    apply R.triple_zero
    · simp [y,a,dir,SliceCore.tuple,e5]
      ring
    · simp [y,a,b,height,dir,SliceCore.tuple,e5]
      ring
  rw [show y = x-a • dir π α β 1 0-b • e5 (π 4) from rfl, map_sub, map_sub, map_smul,
    map_smul,R.flat,smul_zero,sub_zero,smul_eq_mul] at hz
  change w x = _ * b
  rw [mul_comm]
  exact sub_eq_zero.mp hz

lemma below (x : X) (hx : w x * w (e5 (π 4)) < 0) : three π x = pair π x := by
  rw [R.center_weight x] at hx
  have hm : x (π 4) ≤ height π α x := by
    by_contra! hn
    have hp := mul_pos (mul_self_pos.mpr R.ne) (sub_pos.mpr hn)
    linarith only [hp,hx]
  exact max_eq_left (hm.trans (height_bounds π R.reg x).2)

lemma above (x : X) (hx : 0 < w x * w (e5 (π 4))) : three π x = outer π x := by
  rw [R.center_weight x] at hx
  have hm : height π α x ≤ x (π 4) := by
    by_contra! hn
    have hp := mul_neg_of_pos_of_neg (mul_self_pos.mpr R.ne) (sub_neg.mpr hn)
    linarith only [hp,hx]
  exact (outer_value ((height_bounds π R.reg x).1.trans hm)).symm

lemma center : f = pair π ∨ f = outer π := by
  rcases R.center_three with h|h
  · rcases lt_or_gt_of_ne R.ne with hn|hp
    · exact .inl (R.pair_all (by norm_num) le_rfl (.inl
        (h.mono fun y hy hw => (hy hw).trans (R.below y (mul_neg_of_pos_of_neg hw hn)))))
    exact .inr (R.outer_all le_rfl (.inl
      (h.mono fun y hy hw => (hy hw).trans (R.above y (mul_pos hw hp)))))
  rcases lt_or_gt_of_ne R.ne with hn|hp
  · exact .inr (R.outer_all le_rfl (.inr
      (h.mono fun y hy hw => (hy hw).trans (R.above y (mul_pos_of_neg_of_neg hw hn)))))
  exact .inl (R.pair_all (by norm_num) le_rfl (.inr
    (h.mono fun y hy hw => (hy hw).trans (R.below y (mul_neg_of_neg_of_pos hw hp)))))

end Data

theorem Data.classify (R : Data π w f α β c) (hc : 0 ≤ c) :
    (f = pair π ∧ c ≤ 2) ∨ (f = outer π ∧ 2 ≤ c) := by
  rcases lt_trichotomy c 2 with h|h|h
  · exact .inl ⟨R.pair_all hc h.le (R.lower_pair hc 0 (by simpa using h)),h.le⟩
  · subst c
    exact R.center.imp (fun e => ⟨e,le_rfl⟩) (fun e => ⟨e,le_rfl⟩)
  exact .inr ⟨R.outer_all h.le (R.upper_outer hc 0 (by simpa using h)), h.le⟩

end MaxFive.Twin.EqRoof
end
end

/- EqualMixedAxis -/
section
noncomputable section
namespace MaxFive.Twin

theorem mixed_drop_full (i : Fin 5) (y : X4) :
    ∃ (x : X) (t : ℝ), ∀ j, drop5 i x j = y j + t :=
  ⟨insert5 i y, 0, by simp [drop5_insert5]⟩

private theorem not_negative_last {i : Fin 5} {R G : X → ℝ} {c : ℝ}
    (sr : Shallow R) (sg : Shallow G)
    (hj : Jet peak5 (-e5 i) (fun y => R y - relJet c (G y))) : False := by
  have he := (Jet.peak5_neg_e i).unique hj
  by_cases hc : c = 0
  · apply peak4_not_min_slice (drop5 i) (mixed_drop_full i) sr (sr.sub sg)
    intro u
    change fullPeak (drop5 i u) = min (R u) (R u - G u)
    have h := congrFun he u
    simp only [hc, relJet_zero] at h
    rw [h]
    rcases le_total (G u) 0 with h | h
    · rw [rel_of_nonpos h, sub_zero, min_eq_left (by linarith only [h])]
    · rw [rel_of_nonneg h, min_eq_right (by linarith only [h])]
  have sh := sr.sub (sg.relJet_of_ne hc)
  exact peak4_not_min_slice (drop5 i) (mixed_drop_full i) sh sh
    (fun u => (congrFun he u).trans (min_self _).symm)

theorem axis_some_zero (m : Twin) (i : Fin 5) :
    m.u.g (-e5 i) = 0 ∨ m.v.g (-e5 i) = 0 := by
  by_contra! hn
  obtain ⟨_,ha,sa⟩ := m.shAp.jet (-e5 i)
  obtain ⟨_,hu,su⟩ := m.u.toGate.jet_of_ne hn.1
  obtain ⟨_,hv,sv⟩ := m.v.toGate.jet_of_ne hn.2
  obtain ⟨_,ht,st⟩ := m.shT.neg.jet (-e5 i)
  have hj := ((ha.add hu).add hv).sub ht.rectify
  apply not_negative_last (i := i) (c := -m.T (-e5 i)) ((sa.add su).add sv) st
  rw [show peak5 = _ from funext m.plus]
  exact hj

theorem axis_negative_off (m : Twin) (i : Fin 5) (hv : m.v.s = -1)
    (hu : m.u.g (-e5 i) ≠ 0) : m.v.g (-e5 i) = 0 ∧ m.p (-e5 i) = 0 := by
  refine ⟨(m.axis_some_zero i).resolve_left hu, ?_⟩
  by_contra hp
  have ht : 0 < -m.T (-e5 i) := lt_of_not_ge fun e => hp (rel_of_nonpos e)
  obtain ⟨_,ha,sa⟩ := m.shAp.jet (-e5 i)
  obtain ⟨_,hg,sg⟩ := m.u.toGate.jet_of_ne hu
  obtain ⟨_,hb,sb⟩ := m.v.sh.jet (-e5 i)
  obtain ⟨_,hj,sj⟩ := m.shT.neg.jet (-e5 i)
  have he : peak5 = fun x => m.Ap x + m.u.val x - m.p x - rel (m.v.g x) := by
    funext x
    rw [m.plus]
    change m.Ap x + m.u.val x + m.v.s * rel (m.v.g x) - m.p x = _
    rw [hv, neg_one_mul]
    ring
  apply not_negative_last (i := i) (c := m.v.g (-e5 i)) ((sa.add sg).sub sj) sb
  rw [he]
  exact ((ha.add hg).sub (hj.rel_of_pos ht)).sub hb.rectify

namespace EqPair
variable {m : Twin} {k l : ℝ}

theorem some_zero (_h : m.EqPair k l) (i : Fin 5) :
    m.u.g (-e5 i) = 0 ∨ m.v.g (-e5 i) = 0 := m.axis_some_zero i

theorem mixed_plus (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X) :
    peak5 x = m.Ap x + rel (m.u.g x) - rel (m.v.g x) - m.p x := by
  rw [m.plus, Gate.val, Gate.val, hu, hv, one_mul, neg_one_mul, ← sub_eq_add_neg]

theorem mixed_S (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X) :
    m.S x = m.Ap x + m.u.g x - m.v.g x := by
  rw [S, hu, hv, one_mul, neg_one_mul, sub_eq_add_neg]

variable (h : m.EqPair k l)
include h

theorem mixed_minus (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X) :
    peak5 x = m.Ap x + rel (m.u.g x - m.u.w x) - rel (m.v.g x - m.u.w x) + m.q x := by
  have hw := h.vw x
  simp only [PairGate.w_apply, hu, hv, neg_one_mul, one_mul, neg_inj] at hw
  rw [m.minus, ← h.equalA]
  simp only [Gate.val, PairGate.minus, PairGate.w_apply, hu, hv, hw, one_mul,
    neg_one_mul, sub_eq_add_neg]

theorem mixed_bounds (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X) :
    min (m.Ap x) (m.S x) ≤ peak5 x ∧ peak5 x ≤ max (m.Ap x) (m.S x) := by
  have hb := rel_sub_le_rel_sub (m.v.g x - m.u.w x) (m.u.g x - m.u.w x)
  rw [sub_sub_sub_cancel_right] at hb
  have ha := rel_sub_le_rel_sub (m.u.g x) (m.v.g x)
  rw [mixed_S hu hv]
  rcases le_total (m.u.g x) (m.v.g x) with hp | hp
  · rw [rel_of_nonpos (sub_nonpos.mpr hp)] at ha
    rw [rel_of_nonneg (sub_nonneg.mpr hp)] at hb
    rw [min_eq_right (by linarith only [hp]), max_eq_left (by linarith only [hp])]
    constructor <;> linarith only [ha, hb, mixed_plus hu hv x, h.mixed_minus hu hv x,
      m.p_nonneg x, m.q_nonneg x]
  · rw [rel_of_nonneg (sub_nonneg.mpr hp)] at ha
    rw [rel_of_nonpos (sub_nonpos.mpr hp)] at hb
    rw [min_eq_left (by linarith only [hp]), max_eq_right (by linarith only [hp])]
    constructor <;> linarith only [ha, hb, mixed_plus hu hv x, h.mixed_minus hu hv x,
      m.p_nonneg x, m.q_nonneg x]

theorem mixed_le (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X) :
    peak5 x ≤ max (m.Ap x) (m.S x) := (h.mixed_bounds hu hv x).2

theorem mixed_zero (hu : m.u.s = 1) (hv : m.v.s = -1) (i : Fin 5)
    (hlt : peak5 (-e5 i) < m.S (-e5 i)) : m.u.g (-e5 i) = 0 := by
  by_contra hn
  have hz := (h.some_zero i).resolve_left hn
  have hp := (m.axis_negative_off i hv hn).2
  rw [mixed_plus hu hv, mixed_S hu hv, hz, hp, rel_of_nonpos le_rfl] at hlt
  linarith only [hlt, le_rel (m.u.g (-e5 i))]

theorem mixed_axis (hu : m.u.s = 1) (hv : m.v.s = -1) (i : Fin 5) :
    peak5 (-e5 i) = m.Ap (-e5 i) ∨ peak5 (-e5 i) = m.S (-e5 i) := by
  have hl := (h.mixed_bounds hu hv (-e5 i)).1
  have hp := mixed_plus hu hv (-e5 i)
  have hs := mixed_S hu hv (-e5 i)
  by_cases he : m.u.g (-e5 i) = 0
  · rw [he, rel_of_nonpos le_rfl] at hp
    rcases le_total (m.v.g (-e5 i)) 0 with e | e
    · left
      rw [min_eq_left (by linarith only [hs,he,e])] at hl
      rw [rel_of_nonpos e] at hp
      linarith only [hp,hl,m.p_nonneg (-e5 i)]
    · right
      rw [min_eq_right (by linarith only [hs,he,e])] at hl
      rw [rel_of_nonneg e] at hp
      linarith only [hp,hl,m.p_nonneg (-e5 i),hs,he]
  obtain ⟨hz,hq⟩ := m.axis_negative_off i hv he
  rw [hz, rel_of_nonpos le_rfl, hq] at hp
  rcases le_total (m.u.g (-e5 i)) 0 with e | e
  · left; rw [rel_of_nonpos e] at hp; linarith only [hp]
  · right; rw [rel_of_nonneg e] at hp; linarith only [hp,hz,hs]

end EqPair
end MaxFive.Twin
end
end

/- EqualMainClose -/
section
noncomputable section
namespace MaxFive.Twin
open EqRoof
variable {m : Twin} {k l : ℝ}

/-- The only remaining orientation has opposite output signs and the
third coordinate of the outer maximum is the spare coordinate. -/
def EqRoof.MixedCase : Prop :=
  ∃ (n : Twin) (a b : ℝ) (π : Perm), n.EqPair a b ∧ n.u.s = 1 ∧ n.v.s = -1 ∧
    n.u.w (e5 (π 4)) ≠ 0 ∧ (∀ x, n.L x = x (π 2) + x (π 3)) ∧ n.S = outer π

private lemma ap_swap (m : Twin) (x : X) : m.swap.Ap x = m.Ap x := by
  simp only [Ap, Twin.swap]
  ring

namespace EqPair
variable (h : m.EqPair k l)
include h

private lemma minus_pos (hu : m.u.s = 1) (hv : m.v.s = 1) (x : X) :
    peak5 x = m.Ap x + rel (m.u.minus.g x) + rel (m.v.minus.g x) + m.q x := by
  rw [m.minus, ← h.equalA]
  change m.Ap x + m.u.s*rel (m.u.minus.g x) + m.v.s*rel (m.v.minus.g x) + m.q x = _
  rw [hu,hv,one_mul,one_mul]

private lemma S_le (hu : m.u.s = 1) (hv : m.v.s = 1) (x : X) : m.S x ≤ peak5 x := by
  rw [h.S_minus,hu,hv,one_mul,one_mul,h.minus_pos hu hv]
  linarith only [le_rel (m.u.minus.g x), le_rel (m.v.minus.g x), m.q_nonneg x]

private lemma outer_mixed (π : Perm) (hs : m.u.s = 1 ∨ m.v.s = 1)
    (hz : m.u.w (e5 (π 4)) ≠ 0) (hL : ∀ x, m.L x = x (π 2) + x (π 3))
    (hf : m.S = outer π) : MixedCase := by
  rcases m.u.sign with hu|hu
  · rcases m.v.sign with hv|hv
    · have he := h.S_le hu hv (-e5 (π 4))
      rw [hf, peak5_neg_e] at he
      norm_num [outer,e5,π.injective.eq_iff,rel] at he
    exact ⟨m,k,l,π,h,hu,hv,hz,hL,hf⟩
  have hv := hs.resolve_left (by linarith only [hu])
  have hz' : m.swap.u.w (e5 (π 4)) ≠ 0 := by
    change m.v.w (e5 (π 4)) ≠ 0
    rw [h.vw,neg_ne_zero]
    exact hz
  refine ⟨m.swap,l,k,π,h.swap,hv,hu,hz',?_,(funext m.swap_S).trans hf⟩
  intro x
  rw [← h.swap.oddA, ap_swap, ap_swap, h.oddA, hL]

private lemma no_both_pos (i : Fin 5) (hz : m.u.w (e5 i) ≠ 0)
    (hu : m.u.s = 1) (hv : m.v.s = 1)
    (ha : m.Ap (-e5 i) = 0) (hs : m.S (-e5 i) = 0) : False := by
  let x := -e5 i
  have e : m.u.g x + m.v.g x = 0 := by
    rw [S,ha,hu,hv,one_mul,one_mul,zero_add] at hs
    exact hs
  have hg : m.u.g x = 0 ∧ m.v.g x = 0 := by
    rcases h.some_zero i with a|a
    · exact ⟨a, by rw [show m.u.g x = 0 from a, zero_add] at e; exact e⟩
    exact ⟨by rw [show m.v.g x = 0 from a, add_zero] at e; exact e,a⟩
  have he : 0 = 0 + rel (m.u.minus.g x) + rel (m.v.minus.g x) + m.q x := by
    have h' := h.minus_pos hu hv (-e5 i)
    rw [ha,peak5_neg_e] at h'
    exact h'
  have off : m.u.minus.g x ≤ 0 ∧ m.v.minus.g x ≤ 0 := by
    constructor <;> linarith only [he,m.q_nonneg x,le_rel (m.u.minus.g x),
      le_rel (m.v.minus.g x),rel_nonneg (m.u.minus.g x),rel_nonneg (m.v.minus.g x)]
  change m.u.g x - m.u.delta x ≤ 0 ∧ m.v.g x - m.v.delta x ≤ 0 at off
  rw [hg.1,hg.2] at off
  have hw := h.vw x
  rw [PairGate.w_apply,PairGate.w_apply,hu,hv,one_mul,one_mul] at hw
  have h0 : m.u.w x = 0 := by
    rw [PairGate.w_apply,hu,one_mul]
    linarith only [hw,off.1,off.2]
  exact hz (neg_eq_zero.mp ((map_neg m.u.w (e5 i)).symm.trans h0))

private lemma no_both_pair (π : Perm) (hs : m.u.s = 1 ∨ m.v.s = 1)
    (hz : m.u.w (e5 (π 4)) ≠ 0) (ha : m.Ap = pair (pairSwap π)) (he : m.S = pair π) :
    False := by
  let i := π 4
  have p (x : X) : m.Ap x = max (x (π 2)) (x (π 3)) := congrFun ha x
  have q (x : X) : m.S x = max (x (π 0)) (x (π 1)) := congrFun he x
  have mixed : peak5 (e5 i) ≤ max (m.Ap (e5 i)) (m.S (e5 i)) → False := by
    intro h'
    rw [peak5_e,p,q] at h'
    norm_num [i,e5,π.injective.eq_iff] at h'
  rcases m.u.sign with hu|hu
  · rcases m.v.sign with hv|hv
    · exact h.no_both_pos i hz hu hv (by rw [p]; norm_num [i,e5,π.injective.eq_iff])
        (by rw [q]; norm_num [i,e5,π.injective.eq_iff])
    exact mixed (h.mixed_le hu hv _)
  have hv := hs.resolve_left (by linarith only [hu])
  have h' := h.swap.mixed_le hv hu (e5 i)
  rw [ap_swap, m.swap_S] at h'
  exact mixed h'

end EqPair

theorem EqReg.mixed_case (R : m.EqReg) (h : m.EqPair k l) (g : R.Good) : MixedCase := by
  by_contra hnMixed
  have hu (hc : 0 ≤ 1+R.r) : m.S = pair R.C.π ∧ 1+R.r ≤ 2 := by
    rcases (R.left_data h g).classify hc with he|he
    · exact he
    exact (hnMixed (h.outer_mixed R.C.π (R.some_positive g) R.spare_ne g.oddA he.1)).elim
  have hv (hc : 0 ≤ 1-R.r) : m.Ap = pair (pairSwap R.C.π) ∧ 1-R.r ≤ 2 := by
    rcases (R.right_data h g).classify hc with he|he
    · exact he
    have hz : m.flipBoth.u.w (e5 (R.C.π 4)) ≠ 0 := by
      rw [m.flipBoth_w, LinearMap.neg_apply, neg_ne_zero]
      exact R.spare_ne
    exfalso
    apply hnMixed
    apply h.flip.outer_mixed (pairSwap R.C.π) (R.some_positive g) hz
    · intro x
      change m.flipBoth.L x = x (R.C.π 0) + x (R.C.π 1)
      rw [← h.flip.oddA, m.flipBoth_Ap, m.flipBoth_Ap, h.oddS, g.oddS]
    exact (funext m.flipBoth_S).trans he.1
  have he : 0 ≤ 1+R.r := by
    by_contra! hn
    linarith only [hn,(hv (by linarith only [hn])).2]
  have ha := hu he
  have hb := hv (by linarith only [ha.2])
  exact h.no_both_pair R.C.π (R.some_positive g) R.spare_ne hb.1 ha.1

end MaxFive.Twin
end
end

