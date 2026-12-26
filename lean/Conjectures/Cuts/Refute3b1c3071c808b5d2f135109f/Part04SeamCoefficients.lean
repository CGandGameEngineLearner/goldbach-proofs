import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet

/- SeamCoefficients -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.SeamLaws

variable (A : SeamLaws)

private theorem psi_vanish {a b : ℝ} (h : psi a b = 0) (hb : b ≠ 0) : a = 0 := by
  have h' := psi_abs a b
  rw [h,abs_zero] at h'
  by_contra ha
  exact (lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)).ne h'

theorem vanZ_other (x : X) (hv : A.v x = 0)
    (h : A.w x + A.d * A.u x ≠ 0) : A.Z x = 0 := by
  have h₁ := A.pos x
  rw [A.vanW x hv, psi_zero_left, mul_zero, zero_add, hv, mul_zero, add_zero] at h₁
  have ht : A.t ≠ 0 := by rcases A.signT with h|h <;> simp [h]
  exact psi_vanish ((mul_eq_zero.mp h₁).resolve_left ht) h

theorem balance_neg (x : X) :
    psi (A.w x + A.c * A.v x - A.W x) (A.u x) +
    psi (A.w x + A.d * A.u x - A.Z x) (A.v x) =
    psi (A.w x) (A.u x + A.v x) := by
  have h := A.balance (-x)
  simp only [map_neg, A.evW, A.evZ] at h
  rw [show -A.w x + A.c * -A.v x + A.W x = -(A.w x + A.c * A.v x - A.W x) by ring,
    show -A.w x + A.d * -A.u x + A.Z x = -(A.w x + A.d * A.u x - A.Z x) by ring,
    show -A.u x + -A.v x = -(A.u x + A.v x) by ring,
    psi_neg_neg,psi_neg_neg,psi_neg_neg] at h
  exact h

/-- The other axis can be probed where the first clip is strictly internal.
    Testing both opposite inputs cancels the even term. -/
theorem coefficient (e : ℝ) (he : |e| < 1) :
    (0 < e + A.d → A.c = -1) ∧ (e + A.d < 0 → A.c = 1) := by
  by_cases h : e + A.d = 0
  · exact ⟨fun h' => (h'.ne' h).elim,fun h' => (h'.ne h).elim⟩
  obtain ⟨x,hx,hv,hw⟩ := A.free 1 0 e
  obtain ⟨y,hy,hv',hw'⟩ := A.free 0 1 0
  have hw0 := A.vanW x hv
  have hz0 := A.vanZ_other x hv (by simpa [hx,hw] using h)
  let f : ℝ → X := fun r => x + r • y
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hwc : Continuous (fun r => |e + A.c * r| + |A.W (f r)|) :=
    (continuous_const.add (continuous_const.mul continuous_id)).abs.add (A.shW.cont.comp hf).abs
  have hzc : Continuous (fun r => r + |A.Z (f r)|) :=
    continuous_id.add (A.shZ.cont.comp hf).abs
  have hsr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  have hwr : ∀ᶠ r in 𝓝[>] (0 : ℝ), |e + A.c * r| + |A.W (f r)| < 1 := by
    apply (hwc.continuousAt.continuousWithinAt (s := Set.Ioi 0)).eventually_lt_const
    simpa [f,hw0] using he
  have hzr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r + |A.Z (f r)| < |e + A.d| := by
    apply (hzc.continuousAt.continuousWithinAt (s := Set.Ioi 0)).eventually_lt_const
    simpa [f,hz0] using abs_pos.mpr h
  obtain ⟨r,hr,hrw,hrz⟩ := (hsr.and (hwr.and hzr)).exists
  have fu : A.u (f r) = 1 := by simp [f,hx,hy]
  have fv : A.v (f r) = r := by simp [f,hv,hv']
  have fw : A.w (f r) = e := by simp [f,hw,hw']
  have hplus := A.balance (f r)
  have hminus := A.balance_neg (f r)
  have ha := psi_of_abs_le (E := e) (b := 1+r) (by linarith only [he,hr])
  have h₁ := psi_of_abs_le (E := e + A.c*r + A.W (f r)) (b := 1)
    ((abs_add_le _ _).trans hrw.le)
  have h₂ := psi_of_abs_le (E := e + A.c*r - A.W (f r)) (b := 1)
    ((abs_sub _ _).trans hrw.le)
  rw [fu,fv,fw,mul_one,ha,h₁] at hplus
  rw [fu,fv,fw,mul_one,ha,h₂] at hminus
  have hz := le_abs_self (A.Z (f r))
  have hz' := neg_le_abs (A.Z (f r))
  constructor
  · intro hd
    rw [abs_of_pos hd] at hrz
    rw [psi_of_ge (E := e + A.d + A.Z (f r)) hr.le (by linarith only [hrz,hz'])] at hplus
    rw [psi_of_ge (E := e + A.d - A.Z (f r)) hr.le (by linarith only [hrz,hz])] at hminus
    apply mul_right_cancel₀ hr.ne'
    linarith only [hplus,hminus]
  · intro hd
    rw [abs_of_neg hd] at hrz
    rw [psi_of_le (E := e + A.d + A.Z (f r)) hr.le (by linarith only [hrz,hz])] at hplus
    rw [psi_of_le (E := e + A.d - A.Z (f r)) hr.le (by linarith only [hrz,hz'])] at hminus
    apply mul_right_cancel₀ hr.ne'
    linarith only [hplus,hminus]

theorem orientation : (A.c = 1 ∧ A.d = -1) ∨ (A.c = -1 ∧ A.d = 1) := by
  have h : (0 < 0 + A.c → A.d = -1) ∧ (0 + A.c < 0 → A.d = 1) :=
    A.swap.coefficient 0 (by norm_num)
  rcases le_total 0 A.d with hd|hd
  · have hc := (A.coefficient (1/2) (by norm_num)).1 (by linarith only [hd])
    exact .inr ⟨hc,h.2 (by linarith only [hc])⟩
  · have hc := (A.coefficient (-1/2) (by norm_num)).2 (by linarith only [hd])
    exact .inl ⟨hc,h.1 (by linarith only [hc])⟩

end MaxFive.SeamLaws
end
end

/- ClipSign -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive

lemma psi_pos {E b : ℝ} (hE : 0 < E) (hb : 0 < b) : 0 < psi E b := by
  rw [psi_pos_clip hb.le]
  exact lt_of_lt_of_le (lt_min hE hb) (le_max_right _ _)

lemma psi_mul_pos {E b : ℝ} (hE : 0 < E) (hb : b ≠ 0) : 0 < b * psi E b := by
  rcases lt_or_gt_of_ne hb with h|h
  · have hp := mul_pos (neg_pos.mpr h) (psi_pos hE (neg_pos.mpr h))
    rwa [psi_neg_right,neg_mul_neg] at hp
  · exact mul_pos h (psi_pos hE h)

lemma psi_mul_neg {E b : ℝ} (hE : E < 0) (hb : b ≠ 0) : b * psi E b < 0 := by
  have hp := psi_mul_pos (neg_pos.mpr hE) hb
  rwa [psi_neg_left,mul_neg,neg_pos] at hp

lemma psi_sign {E b : ℝ} (hb : b ≠ 0) : 0 ≤ b * psi E b ↔ 0 ≤ E := by
  constructor
  · intro h
    exact le_of_not_gt fun hE => (psi_mul_neg hE hb).not_ge h
  · intro h
    rcases h.eq_or_lt with e|e
    · rw [← e,psi_zero_left,mul_zero]
    · exact (psi_mul_pos e hb).le

section Extend
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {f : A → ℝ} {b p : Form A}

lemma positive_off_kernel (hf : Continuous f) (hb : b ≠ 0) {x : A} (hx : 0 < f x) :
    ∃ z, b z ≠ 0 ∧ 0 < f z := by
  by_cases h : b x = 0
  · have hv : ∃ v, b v ≠ 0 := by
      by_contra! he
      exact hb (LinearMap.ext he)
    obtain ⟨v,hv⟩ := hv
    have hc : Continuous (fun t : ℝ => f (x + t • v)) :=
      hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have ht : Tendsto (fun t : ℝ => f (x + t • v)) (𝓝[>] 0) (𝓝 (f x)) := by
      simpa using (hc.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t,ht₁,ht₂⟩ := (hpos.and (ht.eventually (lt_mem_nhds hx))).exists
    refine ⟨x + t • v,?_,ht₂⟩
    rw [map_add,h,zero_add,map_smul,smul_eq_mul]
    exact mul_ne_zero ht₁.ne' hv
  · exact ⟨x,h,hx⟩

theorem psi_nonneg_extension (hf : Continuous f) (hb : b ≠ 0)
    (h : ∀ x, 0 ≤ b x * psi (f x) (b x)) (x : A) : 0 ≤ f x := by
  by_contra! hx
  obtain ⟨y,hy,ky⟩ := positive_off_kernel hf.neg hb (x := x) (neg_pos.mpr hx)
  exact (psi_mul_neg (neg_pos.mp ky) hy).not_ge (h y)

theorem psi_nonpos_extension (hf : Continuous f) (hb : b ≠ 0)
    (h : ∀ x, b x * psi (f x) (b x) ≤ 0) (x : A) : f x ≤ 0 := by
  by_contra! hx
  obtain ⟨y,hy,ky⟩ := positive_off_kernel hf hb hx
  exact (psi_mul_pos ky hy).not_ge (h y)

theorem psi_linear_rigidity (hf : Continuous f)
    (h : ∀ x, psi (f x) (b x) = p x)
    (hp : ∃ x, 0 < f x) (hn : ∃ x, f x < 0) : b = 0 := by
  by_contra hb
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hn
  obtain ⟨a,ha,fa⟩ := positive_off_kernel hf hb hx
  obtain ⟨d,hd,fd⟩ := positive_off_kernel hf.neg hb (x := y) (neg_pos.mpr hy)
  have pa := psi_mul_pos fa ha
  have pd := psi_mul_neg (neg_pos.mp fd) hd
  rw [h] at pa pd
  have e := h (b a • d - b d • a)
  have hz : b (b a • d - b d • a) = 0 := by
    simp only [map_sub,map_smul,smul_eq_mul]
    ring
  rw [hz,psi_zero_right] at e
  simp only [map_sub,map_smul,smul_eq_mul] at e
  have cross : b a * p d = b d * p a := sub_eq_zero.mp e.symm
  have bad := mul_neg_of_pos_of_neg pa pd
  have good : 0 ≤ b a * p a * (b d * p d) := by
    rw [show b a * p a * (b d * p d) = b a * p d * (b d * p a) by ring,cross]
    exact mul_self_nonneg _
  exact bad.not_ge good

theorem shallow_even_rel_rigidity (hf : Continuous f) (he : ∀ x, f (-x) = f x)
    (h : Shallow (fun x => rel (f x + b x)))
    (hp : ∃ x, 0 < f x) (hn : ∃ x, f x < 0) : b = 0 := by
  obtain ⟨r,hr⟩ := h.odd
  apply psi_linear_rigidity (p := r - b) hf _ hp hn
  intro x
  have e := hr x
  rw [he,map_neg,← sub_eq_add_neg,rel_odd] at e
  rw [LinearMap.sub_apply]
  linarith only [e]

end Extend
end MaxFive
end
end

/- SeamWedge -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.SeamLaws

/-- Multiplication makes the two sign choices disappear simultaneously. -/
private theorem products {s t a b c d : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (hp : s*a + t*c = 0) (hn : s*b + t*d = 0) :
    a*b = c*d := by
  have h : s * s * (a * b) = t * t * (c * d) := by
    rw [mul_mul_mul_comm s s a b, mul_mul_mul_comm t t c d,
      eq_neg_of_add_eq_zero_left hp, eq_neg_of_add_eq_zero_left hn, neg_mul_neg]
  have hs' : s*s = 1 := by rcases hs with rfl|rfl <;> norm_num
  have ht' : t*t = 1 := by rcases ht with rfl|rfl <;> norm_num
  simpa only [hs', ht', one_mul] using h

private theorem positive_pair {a b x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) :
    0 < (a*b) * (psi x a * psi x b) := by
  rw [mul_mul_mul_comm]
  rcases hx.lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (psi_mul_neg h ha) (psi_mul_neg h hb)
  · exact mul_pos (psi_mul_pos h ha) (psi_mul_pos h hb)

private theorem opposite_pair {a b c d x y : ℝ} (h : (a*b)*(c*d) < 0)
    (e : psi x a * psi x b = psi y c * psi y d) : x = 0 ∧ y = 0 := by
  obtain ⟨hab,hcd⟩ := mul_ne_zero_iff.mp h.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hcd
  have hx : x = 0 := by
    by_contra hx
    have hp := positive_pair ha hb hx
    have hy : y ≠ 0 := by
      intro hz
      simp [e,hz] at hp
    have hp' := mul_pos hp (positive_pair hc hd hy)
    rw [e, mul_mul_mul_comm (a*b) _ (c*d) _] at hp'
    exact hp'.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _))
  refine ⟨hx, ?_⟩
  by_contra hy
  have hp := positive_pair hc hd hy
  simp [← e,hx] at hp

variable (A : SeamLaws)

theorem zero_off (hc : A.c = 1) (hd : A.d = -1) (x : X)
    (hr : 0 < A.w x + A.u x + A.v x) (hq : A.w x - A.u x - A.v x < 0)
    (hk : A.w x - A.u x + A.v x ≠ 0) : A.W x = 0 ∧ A.Z x = 0 := by
  have e := products A.signS A.signT (A.pos x) (A.neg x)
  apply opposite_pair _ e
  rw [hc,hd]
  have ht := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hq) (mul_self_pos.mpr hk)
  convert ht using 1
  rcases A.signS with hs|hs <;> rcases A.signT with hs'|hs' <;> rw [hs,hs'] <;> ring

theorem zero_on_wedge (hc : A.c = 1) (hd : A.d = -1) (x : X)
    (hr : 0 < A.w x + A.u x + A.v x) (hq : A.w x - A.u x - A.v x < 0) :
    A.W x = 0 ∧ A.Z x = 0 := by
  let r := A.w + A.u + A.v
  let q := A.w - A.u - A.v
  let k := A.w - A.u + A.v
  have hk : k ≠ 0 := by
    intro h
    obtain ⟨y,hu,hv,hw⟩ := A.free 1 0 0
    have he : k y = 0 := by rw [h,LinearMap.zero_apply]
    simp [k,hu,hv,hw] at he
  let f := fun y => min (min (r y) (-q y)) (|A.W y| + |A.Z y|)
  have hf : Continuous f := (r.continuous_of_finiteDimensional.min
    q.continuous_of_finiteDimensional.neg).min (A.shW.cont.abs.add A.shZ.cont.abs)
  by_contra hx
  have hp : 0 < f x := by
    refine lt_min (lt_min hr (neg_pos.mpr hq)) ?_
    by_cases h : A.W x = 0
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _)
        (abs_pos.mpr (show A.Z x ≠ 0 from fun e => hx ⟨h,e⟩))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
  obtain ⟨y,hy,he⟩ := positive_off_kernel hf hk hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨hw,hz⟩ := A.zero_off hc hd y h₃ (neg_pos.mp h₄) hy
  simp [hw,hz] at h₂

end MaxFive.SeamLaws
end
end

/- SeamRigidity -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive

/-- An open cone of zeros containing a complete affine line rules out
    any ridge whose normal is nonzero on the direction of that line. -/
theorem Shallow.invariant_of_zero_line {f : X → ℝ} (hf : Shallow f)
    (he : ∀ x, f (-x) = f x) {y k : X}
    (h : ∀ t : ℝ, ∀ᶠ z in 𝓝 (y + t • k), f z = 0) (x : X) :
    f (x + k) = f x := by
  obtain ⟨S,L,a,hf',_,_,_,hbad⟩ := hf.intrinsic_ridges
  have hkill (l : Form X) (hl : l ∈ S) : l k = 0 := by
    by_contra hn
    let t := -l y / l k
    have hz : l (y + t • k) = 0 := by
      rw [map_add,map_smul,smul_eq_mul,show t = -l y / l k from rfl,
        div_mul_cancel₀ _ hn,add_neg_cancel]
    exact hbad l hl _ hz 0 0 (by simpa using h t)
  have hsum (z : X) : f z = ∑ l ∈ S, a l * |l z| := by
    have h' := hf' (-z)
    simp only [he z,map_neg,abs_neg] at h'
    linarith only [hf' z,h']
  rw [hsum,hsum]
  exact Finset.sum_congr rfl fun l hl => by rw [map_add,hkill l hl,add_zero]

namespace SeamLaws

variable (A : SeamLaws)

theorem vanish_oriented (hc : A.c = 1) (hd : A.d = -1) (x : X) :
    A.W x = 0 ∧ A.Z x = 0 := by
  obtain ⟨y,hyu,hyv,hyw⟩ := A.free 1 0 0
  have hz (k : X) (hk : A.u k + A.v k = 0) (hw : A.w k = 0)
      (t : ℝ) : ∀ᶠ z in 𝓝 (y + t • k), A.W z = 0 ∧ A.Z z = 0 := by
    let r := A.w + A.u + A.v
    let q := A.w - A.u - A.v
    have hr : 0 < r (y + t • k) := by
      simp only [r,LinearMap.add_apply,map_add,map_smul,smul_eq_mul,hyu,hyv,hyw,hw]
      linarith only [congrArg (fun a => t*a) hk]
    have hq : q (y + t • k) < 0 := by
      simp only [q,LinearMap.sub_apply,map_add,map_smul,smul_eq_mul,hyu,hyv,hyw,hw]
      linarith only [congrArg (fun a => t*a) hk]
    filter_upwards [r.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_gt_nhds hr), q.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_lt_nhds hq)] with z h₁ h₂
    exact A.zero_on_wedge hc hd z h₁ h₂
  constructor
  · obtain ⟨k,hu,hv,hw⟩ := A.free (A.v x) (-A.v x) 0
    have hk := hz k (by rw [hu,hv,add_neg_cancel]) hw
    have h := A.shW.invariant_of_zero_line A.evW (y := y) (k := k)
      (fun t => (hk t).mono fun _ h' => h'.1) x
    exact h.symm.trans (A.vanW _ (by rw [map_add,hv,add_neg_cancel]))
  · obtain ⟨k,hu,hv,hw⟩ := A.free (-A.u x) (A.u x) 0
    have hk := hz k (by rw [hu,hv,neg_add_cancel]) hw
    have h := A.shZ.invariant_of_zero_line A.evZ (y := y) (k := k)
      (fun t => (hk t).mono fun _ h' => h'.2) x
    exact h.symm.trans (A.vanZ _ (by rw [map_add,hu,add_neg_cancel]))

theorem vanish (x : X) : A.W x = 0 ∧ A.Z x = 0 := by
  rcases A.orientation with ⟨hc,hd⟩|⟨hc,hd⟩
  · exact A.vanish_oriented hc hd x
  · exact (A.swap.vanish_oriented hd hc x).symm

end SeamLaws

/-- Both possible orientations, with no assumption on the two output signs. -/
theorem Seam.rigid {m : Single} (s : Seam m) :
    (∀ x, s.F x = s.w x + m.v.half x ∧ s.G x = s.w x - m.u.half x) ∨
    (∀ x, s.G x = s.w x + m.u.half x ∧ s.F x = s.w x - m.v.half x) := by
  obtain ⟨A,_,_,_,hF,hG⟩ := s.laws
  rcases A.orientation with ⟨hc,hd⟩|⟨hc,hd⟩
  · left
    intro x
    rw [hF,hG,(A.vanish x).1,(A.vanish x).2,hc,hd,one_mul,neg_one_mul,add_zero,add_zero,
      ← sub_eq_add_neg]
    exact ⟨rfl,rfl⟩
  · right
    intro x
    rw [hF,hG,(A.vanish x).1,(A.vanish x).2,hc,hd,one_mul,neg_one_mul,add_zero,add_zero,
      ← sub_eq_add_neg]
    exact ⟨rfl,rfl⟩

end MaxFive
end
end

/- JetPeakAxis -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive

def relJet (value slope : ℝ) : ℝ :=
  if 0 < value then slope else if value < 0 then 0 else rel slope

lemma relJet_pos {v : ℝ} (h : 0 < v) (d : ℝ) : relJet v d = d := ite_eq_left h

lemma relJet_neg {v : ℝ} (h : v < 0) (d : ℝ) : relJet v d = 0 := by
  rw [relJet, ite_eq_right h.not_gt, ite_eq_left h]

lemma relJet_zero (d : ℝ) : relJet 0 d = rel d := by simp [relJet]

section Algebra
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {f K D : E → ℝ} {P Q : Form E} {z w : E} {W : Submodule ℝ E}

theorem Jet.rectify (hd : Jet f z D) :
    Jet (fun x => rel (f x)) z (fun u => relJet (f z) (D u)) := by
  rcases lt_trichotomy (f z) 0 with h | h | h
  · simp only [relJet_neg h]
    exact hd.rel_of_neg h
  · simp only [h, relJet_zero]
    exact hd.rel_of_zero h
  · simp only [relJet_pos h]
    exact hd.rel_of_pos h

theorem PairJet.shift (hp : PairJet f z K P Q) (hc : JetCore f W K P) {c : ℝ}
    (hs : ∀ x t, f (x + t • w) = f x + t * c) :
    P w = c ∧ Q w = 0 ∧ ∀ u (t : ℝ), K (u + t • w) = K u := by
  have h₁ := hs 0 1
  have h₂ := hs 0 (-1)
  simp only [zero_add, one_smul, neg_smul, one_mul, neg_mul] at h₁ h₂
  have hP : P w = c := by linarith [hc.odd w]
  have hQ : Q w = 0 := by
    have ha := hp.pos.shift_dir hs 0 1
    have hb := hp.neg.shift_dir hs 0 1
    simp only [one_smul, zero_add, map_zero, one_mul] at ha hb
    linarith
  refine ⟨hP, hQ, fun u t => ?_⟩
  have h := hp.pos.shift_dir hs u t
  rw [map_add, map_add, map_smul, map_smul, hP, hQ, smul_eq_mul, smul_zero] at h
  linarith

end Algebra

abbrev X4 := Fin 4 → ℝ
def unit4 : X4 := fun _ => 1

/-- Paired germs on the four coordinates remaining after deleting i.
The linear terms are restricted to the same four coordinates. -/
structure AxisPair (f : X → ℝ) (i : Fin 5) (K : X4 → ℝ) (P Q : Form X4) : Prop where
  shallow : Shallow K
  even : ∀ u, K (-u) = K u
  odd : ∀ u, f (insert5 i u) - f (-(insert5 i u)) = 2 * P u
  pos : Jet (fun x => f (e5 i + insert5 i x)) 0 (fun u => K u + P u + Q u)
  neg : Jet (fun x => f (-e5 i + insert5 i x)) 0 (fun u => K u + P u - Q u)
  shift : ∀ {c : ℝ}, (∀ x t, f (x + t • unit5) = f x + t * c) →
    (∀ u (t : ℝ), K (u + t • unit4) = K u) ∧
    P unit4 + Q unit4 = c - f (e5 i) ∧ P unit4 - Q unit4 = c + f (-e5 i)

theorem Shallow.axis_pair {f : X → ℝ} (hf : Shallow f) (i : Fin 5) :
    ∃ (K : X4 → ℝ) (P Q : Form X4), AxisPair f i K P Q := by
  obtain ⟨K, P, Q, hc, hp⟩ := hf.jet_pair (e5 i)
  refine ⟨fun x => K (insert5 i x), P.comp (insert5 i), Q.comp (insert5 i),
    hc.shallow.comp _, fun u => ?_, fun u => hc.odd _, hp.pos.germ_comp _, hp.neg.germ_comp _, ?_⟩
  · rw [map_neg, hc.even]
  intro c hs
  obtain ⟨hP, hQ, hK⟩ := hp.toPairJet.shift hc hs
  have he : insert5 i unit4 = unit5 - e5 i := insert5_unit i
  refine ⟨fun u t => ?_, ?_, ?_⟩
  · have h : -(t • e5 i) ∈ ℝ ∙ e5 i :=
      Submodule.neg_mem _ (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _))
    rw [map_add, map_smul, he, smul_sub, ← add_sub_assoc, sub_eq_add_neg, hc.invariant _ _ h, hK]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, he, map_sub, map_sub, hP, hQ, hp.pos_value]
    ring
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, he, map_sub, map_sub, hP, hQ, hp.neg_value]
    ring

namespace AxisPair
variable {f : X → ℝ} {i : Fin 5} {K : X4 → ℝ} {P Q : Form X4}

theorem inv (hp : AxisPair f i K P Q) (hi : Invariant f) :
    (∀ u (t : ℝ), K (u + t • unit4) = K u) ∧
    P unit4 + Q unit4 = -f (e5 i) ∧ P unit4 - Q unit4 = f (-e5 i) := by
  simpa using hp.shift (c := 0) (by simpa [Invariant] using hi)

theorem rel_pos (hp : AxisPair f i K P Q) :
    Jet (fun x => rel (f (e5 i + insert5 i x))) 0
      (fun u => relJet (f (e5 i)) (K u + P u + Q u)) := by
  simpa only [map_zero, add_zero] using hp.pos.rectify

theorem rel_neg (hp : AxisPair f i K P Q) :
    Jet (fun x => rel (f (-e5 i + insert5 i x))) 0
      (fun u => relJet (f (-e5 i)) (K u + P u - Q u)) := by
  simpa only [map_zero, add_zero] using hp.neg.rectify

theorem gate_pos {a : Gate} (hp : AxisPair a.g i K P Q) :
    Jet (fun x => a.val (e5 i + insert5 i x)) 0
      (fun u => a.s * relJet (a.g (e5 i)) (K u + P u + Q u)) :=
  hp.rel_pos.mul a.s

theorem gate_neg {a : Gate} (hp : AxisPair a.g i K P Q) :
    Jet (fun x => a.val (-e5 i + insert5 i x)) 0
      (fun u => a.s * relJet (a.g (-e5 i)) (K u + P u - Q u)) :=
  hp.rel_neg.mul a.s

theorem sub_lin (hp : AxisPair f i K P Q) (l : Form X) :
    AxisPair (fun x => f x - l x) i K (P - l.comp (insert5 i)) Q := by
  refine ⟨hp.shallow, hp.even, fun u => ?_, ?_, ?_, ?_⟩
  · rw [map_neg, LinearMap.sub_apply, LinearMap.comp_apply]
    linarith [hp.odd u]
  · convert hp.pos.sub ((Jet.lin (z := e5 i) l).germ_comp (insert5 i)) using 1
    funext u
    rw [LinearMap.sub_apply, LinearMap.comp_apply]
    ring
  · convert hp.neg.sub ((Jet.lin (z := -e5 i) l).germ_comp (insert5 i)) using 1
    funext u
    rw [LinearMap.sub_apply, LinearMap.comp_apply]
    ring
  intro c hs
  have h : ∀ x t, f (x + t • unit5) = f x + t * (c + l unit5) := by
    intro x t
    have he := hs x t
    rw [map_add, map_smul, smul_eq_mul] at he
    linarith
  obtain ⟨hK, ha, hb⟩ := hp.shift h
  have he : insert5 i unit4 = unit5 - e5 i := insert5_unit i
  refine ⟨hK, ?_, ?_⟩
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, he, map_sub]
    linarith
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, he, map_sub, map_neg]
    linarith

theorem minus {a : PairGate} (hp : AxisPair a.g i K P Q) :
    AxisPair a.minus.g i K (P - a.delta.comp (insert5 i)) Q :=
  hp.sub_lin a.delta

end AxisPair

namespace Single
variable (m : Single) {i : Fin 5} {K H J : X4 → ℝ} {P Q A B C D : Form X4}

theorem axis_id (hr : AxisPair m.R i K P Q) (hu : AxisPair m.u.g i H A B)
    (hv : AxisPair m.v.g i J C D) :
    (∀ x, 0 = K x + P x + Q x +
      m.u.s * relJet (m.u.g (e5 i)) (H x + A x + B x) +
      m.v.s * relJet (m.v.g (e5 i)) (J x + C x + D x)) ∧
    (∀ x, fullPeak x = K x + P x - Q x +
      m.u.s * relJet (m.u.g (-e5 i)) (H x + A x - B x) +
      m.v.s * relJet (m.v.g (-e5 i)) (J x + C x - D x)) := by
  constructor
  · have h := (hr.pos.add (hu.gate_pos (a := m.u))).add (hv.gate_pos (a := m.v))
    have he : (fun x => peak5 (e5 i + insert5 i x)) =
        (fun x => m.R (e5 i + insert5 i x) + m.u.val (e5 i + insert5 i x) +
          m.v.val (e5 i + insert5 i x)) := funext fun _ => m.eq _
    rw [← he] at h
    exact congrFun ((Jet.peak5_e_insert i).unique h)
  · have h := (hr.neg.add (hu.gate_neg (a := m.u))).add (hv.gate_neg (a := m.v))
    have he : (fun x => peak5 (-e5 i + insert5 i x)) =
        (fun x => m.R (-e5 i + insert5 i x) + m.u.val (-e5 i + insert5 i x) +
          m.v.val (-e5 i + insert5 i x)) := funext fun _ => m.eq _
    rw [← he] at h
    exact congrFun ((Jet.peak5_neg_e_insert i).unique h)

theorem axis_delta (hr : AxisPair m.R i K P Q) (hu : AxisPair m.u.g i H A B)
    (hv : AxisPair m.v.g i J C D) (x : X4) :
    fullPeak x = -2 * Q x +
      m.u.s * (relJet (m.u.g (-e5 i)) (H x + A x - B x) -
        relJet (m.u.g (e5 i)) (H x + A x + B x)) +
      m.v.s * (relJet (m.v.g (-e5 i)) (J x + C x - D x) -
        relJet (m.v.g (e5 i)) (J x + C x + D x)) := by
  obtain ⟨ha, hb⟩ := m.axis_id hr hu hv
  linarith only [ha x, hb x]

end Single
end MaxFive
end
end

/- JetPeakCover -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive
section General
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {K : E → ℝ} {L : Form E}

private theorem positive_tip (hk : Shallow K) (he : ∀ x, K (-x) = K x)
    (hl : L ≠ 0) {x : E} (hx : 0 < K x) : ∃ u, 0 < L u ∧ 0 < K u := by
  rcases lt_trichotomy (L x) 0 with h | h | h
  · exact ⟨-x, by simpa using h, by rwa [he]⟩
  · have hv : ∃ v, 0 < L v := by
      by_contra! ha
      apply hl
      ext v
      rw [LinearMap.zero_apply]
      exact le_antisymm (ha v) (by simpa using ha (-v))
    obtain ⟨v, h₁⟩ := hv
    obtain ⟨D, hd, _⟩ := hk.jet x
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t, ht, h₂⟩ := (hp.and ((hd.tendsto v).eventually_const_lt hx)).exists
    refine ⟨x + t • v, ?_, h₂⟩
    rw [map_add, h, zero_add, map_smul, smul_eq_mul]
    exact mul_pos ht h₁
  · exact ⟨x, h, hx⟩

/-- A sign-changing even part prevents a nonzero linear tilt from having
a shallow positive part. The proof uses only two rays and linearity. -/
theorem Shallow.rel_linear_zero (hk : Shallow K) (he : ∀ x, K (-x) = K x)
    (hpos : ∃ x, 0 < K x) (hneg : ∃ x, K x < 0)
    (hr : Shallow (fun x => rel (K x + L x))) : L = 0 := by
  by_contra hl
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  obtain ⟨x, hx, hx'⟩ := positive_tip hk he hl ha
  obtain ⟨y, hy, hy'⟩ := positive_tip hk.neg (fun v => by rw [he]) hl (neg_pos.mpr hb)
  obtain ⟨M, hm⟩ := hr.odd
  have h (u : E) : M u = rel (K u + L u) - rel (K u - L u) := by
    rw [← hm, he, map_neg, sub_eq_add_neg (K u)]
  have hu : L x < M x := by
    rw [h, rel_of_nonneg (add_nonneg hx'.le hx.le)]
    rcases le_total (K x - L x) 0 with he | he
    · rw [rel_of_nonpos he]; linarith
    · rw [rel_of_nonneg he]; linarith
  have hv : M y < L y := by
    rw [h, rel_of_nonpos (show K y - L y ≤ 0 by linarith)]
    rcases le_total (K y + L y) 0 with he | he
    · rw [rel_of_nonpos he]; linarith
    · rw [rel_of_nonneg he]; linarith
  let v := L y • x - L x • y
  have hL : L v = 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul]
    ring
  have hM : M v = 0 := by rw [h, hL, add_zero, sub_zero, sub_self]
  simp only [v, map_sub, map_smul, smul_eq_mul] at hM
  linarith only [hM, mul_lt_mul_of_pos_left hu hy, mul_lt_mul_of_pos_left hv hx]

theorem Shallow.relJet_of_ne (hk : Shallow K) {v : ℝ} (hv : v ≠ 0) :
    Shallow (fun u => relJet v (K u)) := by
  rcases hv.lt_or_gt with h | h
  · simp only [relJet_neg h]
    exact Shallow.zero
  · simp only [relJet_pos h]
    exact hk

end General

namespace AxisPair
variable {f : X → ℝ} {i : Fin 5} {K : X4 → ℝ} {P Q : Form X4}

theorem shallow_pos (h : AxisPair f i K P Q) : Shallow (fun u => K u + P u + Q u) :=
  (h.shallow.add (.lin P)).add (.lin Q)

theorem shallow_neg (h : AxisPair f i K P Q) : Shallow (fun u => K u + P u - Q u) :=
  (h.shallow.add (.lin P)).sub (.lin Q)

theorem shallow_gate_pos {a : Gate} (h : AxisPair a.g i K P Q) (ha : a.g (e5 i) ≠ 0) :
    Shallow (fun u => a.s * relJet (a.g (e5 i)) (K u + P u + Q u)) :=
  (h.shallow_pos.relJet_of_ne ha).mul a.s

theorem shallow_gate_neg {a : Gate} (h : AxisPair a.g i K P Q) (ha : a.g (-e5 i) ≠ 0) :
    Shallow (fun u => a.s * relJet (a.g (-e5 i)) (K u + P u - Q u)) :=
  (h.shallow_neg.relJet_of_ne ha).mul a.s

end AxisPair

section Peak
variable {ι : Type} [Fintype ι] [Nonempty ι] {z : ι → ℝ} {i j k : ι}

private lemma odd_test {x : ι → ℝ} (hi : z i = fullPeak z) (hj : z j = fullPeak z)
    (hx : ∀ l, 0 ≤ x l ∧ x l ≤ 1) (hxi : x i = 1) (hxj : x j = 0) :
    peakJet z x - peakJet z (-x) = 1 := by
  have h₁ : peakJet z x = 1 :=
    le_antisymm (peakJet_le fun l _ => (hx l).2) (hxi ▸ peakJet_ge hi x)
  have h₂ : peakJet z (-x) = 0 := by
    refine le_antisymm (peakJet_le fun l _ => neg_nonpos.mpr (hx l).1) ?_
    simpa [hxj] using peakJet_ge hj (-x)
  rw [h₁, h₂, sub_zero]

theorem peakJet_not_shallow (hi : z i = fullPeak z) (hj : z j = fullPeak z)
    (hk : z k = fullPeak z) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Shallow (peakJet z) := by
  classical
  intro hs
  obtain ⟨L, hL⟩ := hs.odd
  let x : ι → ℝ := fun l => if l = i then 1 else 0
  let y : ι → ℝ := fun l => if l = j then 1 else 0
  have hx : L x = 1 := by
    rw [← hL]
    exact odd_test hi hk (by intro l; unfold x; split <;> simp) (by simp [x]) (by simp [x, hik.symm])
  have hy : L y = 1 := by
    rw [← hL]
    exact odd_test hj hk (by intro l; unfold y; split <;> simp) (by simp [y]) (by simp [y, hjk.symm])
  have hxy : L (x + y) = 1 := by
    rw [← hL]
    refine odd_test hi hk ?_ (by simp [x, y, hij]) (by simp [x, y, hik.symm, hjk.symm])
    intro l
    by_cases e : l = i
    · simp [x, y, e, hij]
    · simp only [Pi.add_apply, x, y, ite_eq_right e, zero_add]
      split <;> simp
  rw [map_add, hx, hy] at hxy
  norm_num at hxy

end Peak

theorem Gate.jet_of_ne (a : Gate) {z : X} (h : a.g z ≠ 0) :
    ∃ D, Jet a.val z D ∧ Shallow D := by
  obtain ⟨D, hd, hs⟩ := a.sh.jet z
  exact ⟨_, hd.rectify.mul a.s, (hs.relJet_of_ne h).mul a.s⟩

theorem Single.cover_three (m : Single) {z : X} {i j k : Fin 5}
    (hi : z i = peak5 z) (hj : z j = peak5 z) (hk : z k = peak5 z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    m.u.g z = 0 ∨ m.v.g z = 0 := by
  by_contra! h
  obtain ⟨_, hr, sr⟩ := m.sh.jet z
  obtain ⟨_, hu, su⟩ := m.u.jet_of_ne h.1
  obtain ⟨_, hv, sv⟩ := m.v.jet_of_ne h.2
  have hg := (hr.add hu).add hv
  rw [← funext m.eq] at hg
  apply peakJet_not_shallow hi hj hk hij hik hjk
  rw [(Jet.peak5 z).unique hg]
  exact (sr.add su).add sv

theorem Single.axis_zero (m : Single) (i : Fin 5) :
    m.u.g (-e5 i) = 0 ∨ m.v.g (-e5 i) = 0 := by
  have h (k : Fin 4) : (-e5 i) (i.succAbove k) = peak5 (-e5 i) := by
    rw [peak5_neg_e, Pi.neg_apply, e5_other (i.succAbove_ne k), neg_zero]
  exact m.cover_three (h 0) (h 1) (h 2)
    (by simp) (by simp) (by simp)

end MaxFive
end
end

/- JetPeakPairing -/
section
noncomputable section
namespace MaxFive

def pairDiff (π : Equiv.Perm (Fin 4)) (x : X4) :=
  max (x (π 0)) (x (π 1)) - max (x (π 2)) (x (π 3))

def pairEven (π : Equiv.Perm (Fin 4)) (x : X4) :=
  (|x (π 0) - x (π 1)| - |x (π 2) - x (π 3)|) / 2

private def axisCoord (j : Fin 4) : Form X4 := LinearMap.proj j

def pairMean (π : Equiv.Perm (Fin 4)) : Form X4 :=
  (1/2 : ℝ) • ((axisCoord (π 0) + axisCoord (π 1)) -
    (axisCoord (π 2) + axisCoord (π 3)) : Form X4)

theorem pairMean_apply (π : Equiv.Perm (Fin 4)) (x : X4) :
    pairMean π x = (x (π 0) + x (π 1) - (x (π 2) + x (π 3))) / 2 := by
  change 1/2 * (x (π 0) + x (π 1) - (x (π 2) + x (π 3))) = _
  ring

theorem pairEven_neg (π : Equiv.Perm (Fin 4)) (x : X4) :
    pairEven π (-x) = pairEven π x := by
  simp only [pairEven, Pi.neg_apply, neg_sub_neg, abs_sub_comm (x (π 1)) (x (π 0)),
    abs_sub_comm (x (π 3)) (x (π 2))]

private lemma max_split (x y : ℝ) : max x y = (|x-y| + x + y)/2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem pairDiff_eq (π : Equiv.Perm (Fin 4)) (x : X4) :
    pairDiff π x = pairEven π x + pairMean π x := by
  rw [pairDiff, max_split, max_split, pairEven, pairMean_apply]
  ring

theorem pairDiff_parts {K : X4 → ℝ} {A B : Form X4} {π : Equiv.Perm (Fin 4)}
    (he : ∀ x, K (-x) = K x) (h : ∀ x, K x + A x - B x = pairDiff π x) :
    K = pairEven π ∧ A - B = pairMean π := by
  have e (x : X4) : K x = pairEven π x ∧ A x - B x = pairMean π x := by
    have ha := h x
    have hb := h (-x)
    rw [pairDiff_eq] at ha
    rw [pairDiff_eq, he, pairEven_neg, map_neg, map_neg, map_neg] at hb
    constructor <;> linarith
  exact ⟨funext fun x => (e x).1, LinearMap.ext fun x => (e x).2⟩

def e4 (j : Fin 4) : X4 := Pi.single j 1

lemma e4_apply (i j : Fin 4) : e4 i j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [e4, h]

lemma drop5_e_other (i : Fin 5) (k : Fin 4) :
    drop5 i (e5 (i.succAbove k)) = e4 k := by
  ext j
  rw [drop5_apply, e4_apply]
  by_cases h : j = k
  · simp [h, e5_same]
  · rw [ite_eq_right h, e5_other (by simpa using h)]

theorem pairEven_changes (π : Equiv.Perm (Fin 4)) :
    (∃ x, 0 < pairEven π x) ∧ (∃ x, pairEven π x < 0) := by
  refine ⟨⟨e4 (π 0), ?_⟩, ⟨e4 (π 2), ?_⟩⟩ <;>
    norm_num [pairEven, e4_apply, π.injective.eq_iff]

theorem pairMean_abs_e4 (π : Equiv.Perm (Fin 4)) (j : Fin 4) :
    |pairMean π (e4 j)| = 1/2 := by
  obtain ⟨k, rfl⟩ := π.surjective j
  fin_cases k <;> norm_num [pairMean_apply, e4_apply, π.injective.eq_iff]

/-- The odd form of the gate is a full difference of its input values.
The restriction below equals one difference of pair means. -/
structure AxisRigid (a : Gate) (i : Fin 5) (π : Equiv.Perm (Fin 4)) : Prop where
  sign : a.s = 1
  neg : Jet (fun x => a.g (-e5 i + insert5 i x)) 0 (pairDiff π)
  pos : Jet (fun x => a.g (e5 i + insert5 i x)) 0 (pairEven π)
  b : ∀ x, a.b x = pairMean π (drop5 i x)

namespace AxisRigid
variable {a : Gate} {i : Fin 5} {π : Equiv.Perm (Fin 4)}

theorem b_insert (h : AxisRigid a i π) (x : X4) : a.b (insert5 i x) = pairMean π x := by
  rw [h.b, drop5_insert5]

theorem b_e (h : AxisRigid a i π) : a.b (e5 i) = 0 := by
  rw [h.b, drop5_e, map_zero]

theorem b_abs (h : AxisRigid a i π) {j : Fin 5} (hj : j ≠ i) : |a.b (e5 j)| = 1/2 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [h.b, drop5_e_other, pairMean_abs_e4]

theorem signedB_abs (h : AxisRigid a i π) {j : Fin 5} (hj : j ≠ i) :
    |a.signedB (e5 j)| = 1/2 := by
  rw [a.signedB_apply, h.sign, one_mul, h.b_abs hj]

theorem not_multiple (h : AxisRigid a i π) (σ : Equiv.Perm (Fin 4)) {c : ℝ}
    (hc : |c| ≠ 1) : ¬ ∀ x : X4, a.b (insert5 i x) = c * pairMean σ x := by
  intro he
  have eq := congrArg abs (he (e4 0))
  rw [h.b_insert, abs_mul, pairMean_abs_e4, pairMean_abs_e4] at eq
  exact hc (by linarith)

theorem not_double (h : AxisRigid a i π) (σ : Equiv.Perm (Fin 4)) :
    ¬ ∀ x : X4, a.b (insert5 i x) = 2 * pairMean σ x :=
  h.not_multiple σ (by norm_num)

end AxisRigid
end MaxFive
end
end

/- FourMax -/
section
noncomputable section

namespace MaxFive.Four

/-- The odd-difference form, in the pencil of the two pair sums. -/
def OddAt (U : Space → ℝ) (p : ℝ) : Prop :=
  ∀ x, U x - U (-x) = sndSum x + p * gap x

theorem OddAt.high {U : Space → ℝ} {p : ℝ} (h : OddAt U p) (hp : 1 ≤ p)
    (x : Space) (hx : 0 < gap x) : fstSum x ≤ U x - U (-x) := by
  have hmul := mul_le_mul_of_nonneg_right hp hx.le
  rw [h x]
  linarith only [hmul, gap_eq x]

def sector := {x : Space | 0 < gap x ∧ bot x < top x}

theorem open_sector : IsOpen sector := by
  have h₁ : Continuous top := (continuous_apply 0).max (continuous_apply 1)
  have h₂ : Continuous bot := (continuous_apply 2).max (continuous_apply 3)
  have h₀ : Continuous (fun _ : Space => (0 : ℝ)) := continuous_const
  exact (isOpen_lt h₀ gap.continuous_of_finiteDimensional).inter (isOpen_lt h₂ h₁)

private theorem gap_base : gap base = 2 := by norm_num [gap_eq, fstSum, sndSum, base]
private theorem gap_skew : gap skew = 0 := by norm_num [gap_eq, fstSum, sndSum, skew]

private theorem base_sector (r : ℝ) : base + r • skew ∈ sector := by
  refine ⟨by rw [map_add, map_smul, gap_base, gap_skew]; norm_num, ?_⟩
  rcases le_total 0 r with h | h
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    simp [bot, base, skew]
    linarith
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    simp [bot, base, skew]
    linarith

/-- The sector meets every central hyperplane other than the equal-sums plane. -/
theorem meet_sector (l : Form Space) (hl : l ≠ 0)
    (hne : LinearMap.ker l ≠ LinearMap.ker gap) :
    ∃ x ∈ sector, l x = 0 := by
  by_cases hs : l skew = 0
  · have hg : gap ≠ 0 := by
      intro h
      have := gap_base
      rw [h, LinearMap.zero_apply] at this
      norm_num at this
    obtain ⟨y,hy,hgy⟩ := Shallow.exists_ker_witness hl hg hne
    obtain ⟨x,hx,hgx⟩ : ∃ x, l x = 0 ∧ 0 < gap x := by
      rcases lt_or_gt_of_ne hgy with hn | hp
      · exact ⟨-y, by simp [hy], by simpa using hn⟩
      · exact ⟨y,hy,hp⟩
    let r := bot x - x 0 + 1
    refine ⟨x + r • skew, ⟨by simpa [gap_skew] using hgx, ?_⟩, by simp [hx, hs]⟩
    apply lt_of_lt_of_le _ (le_max_left _ _)
    have hb : bot (x + r • skew) = bot x := by simp [bot, skew]
    have ht : (x + r • skew) 0 = x 0 + r := by simp [skew]
    rw [hb, ht]
    unfold r
    linarith
  refine ⟨_, base_sector (-l base / l skew), ?_⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hs, add_neg_cancel]

private theorem pairOdd (a b : ℝ) : max a b - max (-a) (-b) = a + b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_left (neg_le_neg h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_le_neg h)]
    ring

private theorem topOdd (x : Space) : top x - top (-x) = fstSum x := pairOdd _ _
private theorem botOdd (x : Space) : bot x - bot (-x) = sndSum x := pairOdd _ _

theorem shallow_top : Shallow top := by
  convert (Shallow.lin (coord 1)).add (Shallow.hinge (coord 0 - coord 1)) using 1
  funext x
  change max (x 0) (x 1) = x 1 + max 0 (x 0 - x 1)
  rcases le_total (x 0) (x 1) with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem sector_odd (x : Space) (hx : x ∈ sector) :
    sndSum x < peak x - peak (-x) := by
  obtain ⟨hg,hw⟩ := hx
  rw [gap_eq] at hg
  unfold peak
  rw [max_eq_left hw.le]
  rcases le_total (top (-x)) (bot (-x)) with h | h
  · rw [max_eq_right h]
    linarith only [hw, botOdd x]
  · rw [max_eq_left h]
    linarith only [hg, topOdd x]

private theorem sector_active {U V : Space → ℝ} {q : ℝ}
    (h : ∀ x, peak x = max (U x) (V x)) (hv : OddAt V q) (hq : q ≤ 0)
    (x : Space) (hx : x ∈ sector) : U x = top x := by
  have hvn : V (-x) ≤ peak (-x) := (le_max_right _ _).trans_eq (h _).symm
  have hvx : V x < peak x := by
    linarith only [hvn, hv x, sector_odd x hx, mul_nonpos_of_nonpos_of_nonneg hq hx.1.le]
  have hu : U x = peak x := by
    rcases le_total (U x) (V x) with he | he
    · exact (hvx.ne ((h x).trans (max_eq_right he)).symm).elim
    · exact ((h x).trans (max_eq_left he)).symm
  exact hu.trans (max_eq_left hx.2.le)

/-- Once the odd part is specified, the values on the winning sector determine
the whole function. Subtract the unique possible fold in the equal-sums plane. -/
theorem max_profile {U V : Space → ℝ} {p q : ℝ} (hu : Shallow U)
    (h : ∀ x, peak x = max (U x) (V x))
    (hU : OddAt U p) (hV : OddAt V q) (hq : q ≤ 0) (x : Space) :
    U x - top x = ((p - 1) / 2) * (gap x - |gap x|) := by
  let f := fun z => U z - top z - ((p - 1) / 2) * (gap z - |gap z|)
  have hf : Shallow f :=
    (hu.sub shallow_top).sub (((Shallow.lin gap).sub (Shallow.ridge gap)).mul _)
  have he (z : Space) : f (-z) = f z := by
    unfold f
    rw [map_neg, abs_neg]
    linarith only [hU z, topOdd z, gap_eq z]
  have hz (z : Space) (hz : z ∈ sector) : f z = 0 := by
    unfold f
    rw [sector_active h hV hq z hz, abs_of_pos hz.1]
    ring
  have hw : ∃ z ∈ sector, gap z ≠ 0 := by
    have hb : base ∈ sector := by simpa using base_sector 0
    exact ⟨base, hb, hb.1.ne'⟩
  exact sub_eq_zero.mp (hf.zero_of_open_even gap he open_sector hz meet_sector hw x)

def exchange : Space →ₗ[ℝ] Space :=
  LinearMap.pi fun i => coord (![2, 3, 0, 1] i)

theorem exchange_twice (x : Space) : exchange (exchange x) = x := by
  funext i
  fin_cases i <;> rfl

theorem top_exchange (x : Space) : top (exchange x) = bot x := rfl
theorem bot_exchange (x : Space) : bot (exchange x) = top x := rfl
theorem gap_exchange (x : Space) : gap (exchange x) = -gap x := by
  change sndSum x - fstSum x = -(fstSum x - sndSum x)
  ring

theorem OddAt.exchange {U : Space → ℝ} {p : ℝ} (h : OddAt U p) :
    OddAt (fun x => U (Four.exchange x)) (1-p) := by
  intro x
  change U (Four.exchange x) - U (Four.exchange (-x)) = _
  rw [map_neg, h _, gap_exchange]
  change fstSum x + p * (-gap x) = _
  rw [gap_eq]
  ring

theorem max_exchange {U V : Space → ℝ} (h : ∀ x, peak x = max (U x) (V x))
    (x : Space) : peak x = max (V (exchange x)) (U (exchange x)) := by
  rw [max_comm, ← h]
  exact max_comm _ _

theorem max_top {U V : Space → ℝ} {p q : ℝ} (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, peak x = max (U x) (V x))
    (hU : OddAt U p) (hV : OddAt V q) (hp : 1 ≤ p) (hq : q ≤ 0) :
    ∀ x, U x = top x := by
  let z : Space := ![1, -3, 0, 0]
  have hu₀ := max_profile hu h hU hV hq z
  have hv₀ := max_profile (hv.comp exchange) (max_exchange h) hV.exchange hU.exchange
    (sub_nonpos.mpr hp) (exchange z)
  rw [exchange_twice, top_exchange, gap_exchange] at hv₀
  have hm := h z
  norm_num [gap_eq, peak, top, bot, fstSum, sndSum, z] at hu₀ hv₀ hm
  have h₁ : p = 1 := by
    rcases le_total (U z) (V z) with he | he
    · rw [max_eq_right he] at hm
      linarith only [hm,hv₀]
    · rw [max_eq_left he] at hm
      linarith only [hm,hu₀]
  intro x
  have hx := max_profile hu h hU hV hq x
  rw [h₁, sub_self, zero_div, zero_mul, sub_eq_zero] at hx
  exact hx

theorem max_both {U V : Space → ℝ} {p q : ℝ} (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, peak x = max (U x) (V x))
    (hU : OddAt U p) (hV : OddAt V q) (hp : 1 ≤ p) (hq : q ≤ 0) :
    (∀ x, U x = top x) ∧ ∀ x, V x = bot x := by
  refine ⟨max_top hu hv h hU hV hp hq, fun x => ?_⟩
  have hx := max_top (hv.comp exchange) (hu.comp exchange) (max_exchange h)
    hV.exchange hU.exchange (by linarith) (by linarith) (exchange x)
  rwa [exchange_twice, top_exchange] at hx

end MaxFive.Four
end
end

/- FourFull -/
section
noncomputable section
namespace MaxFive
namespace Four

def reindex (π : Equiv.Perm (Fin 4)) : Space →ₗ[ℝ] Space :=
  LinearMap.pi fun i => coord (π.symm i)

theorem reindex_at (π : Equiv.Perm (Fin 4)) (x : Space) (i : Fin 4) :
    reindex π x (π i) = x i := by
  change x (π.symm (π i)) = x i
  rw [Equiv.symm_apply_apply]

theorem reindex_back (π : Equiv.Perm (Fin 4)) (x : Space) :
    reindex π (fun i => x (π i)) = x := by
  funext i
  change x (π (π.symm i)) = x i
  rw [Equiv.apply_symm_apply]

private theorem ge_coord (x : Space) (j : Fin 4) : x j ≤ peak x := by
  unfold peak top bot
  fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem peak_reindex (π : Equiv.Perm (Fin 4)) (x : Space) :
    MaxSaturation.peak (reindex π x) = peak x := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := MaxSaturation.peak_at (reindex π x)
    exact hi.trans_le (ge_coord x (π.symm i))
  have h (i : Fin 4) : x i ≤ MaxSaturation.peak (reindex π x) :=
    (reindex_at π x i).symm.trans_le (MaxSaturation.peak_ge _ _)
  exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

private theorem min_bounds (a b c d : ℝ) :
    min (a - c) (b - d) ≤ min a b - min c d ∧
    min a b - min c d ≤ max (a - c) (b - d) := by
  constructor
  · rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (sub_le_sub_left (min_le_left _ _) _)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (sub_le_sub_left (min_le_right _ _) _)
  · rcases le_total c d with h | h
    · rw [min_eq_left h]
      exact (sub_le_sub_right (min_le_left _ _) _).trans (le_max_left _ _)
    · rw [min_eq_right h]
      exact (sub_le_sub_right (min_le_right _ _) _).trans (le_max_right _ _)

private theorem max_bounds (a b c d : ℝ) :
    min (a - c) (b - d) ≤ max a b - max c d ∧
    max a b - max c d ≤ max (a - c) (b - d) := by
  constructor
  · rcases le_total c d with h | h
    · rw [max_eq_right h]
      exact (min_le_right _ _).trans (sub_le_sub_right (le_max_right _ _) _)
    · rw [max_eq_left h]
      exact (min_le_left _ _).trans (sub_le_sub_right (le_max_left _ _) _)
  · rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact (sub_le_sub_left (le_max_right _ _) _).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (sub_le_sub_left (le_max_left _ _) _).trans (le_max_left _ _)

private theorem normalize {U V : Space → ℝ} (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, min (U x - U (-x)) (V x - V (-x)) ≤
      MaxSaturation.peak x - MaxSaturation.peak (-x) ∧
      MaxSaturation.peak x - MaxSaturation.peak (-x) ≤ max (U x - U (-x)) (V x - V (-x))) :
    ∃ (π : Equiv.Perm (Fin 4)) (p q : ℝ), 1 ≤ p ∧ q ≤ 0 ∧
      OddAt (fun x => U (reindex π x)) p ∧ OddAt (fun x => V (reindex π x)) q := by
  obtain ⟨P, hP⟩ := hu.odd
  obtain ⟨Q, hQ⟩ := hv.odd
  obtain ⟨π, p, q, hp, hq, h₁, h₂⟩ := oddPeak4_sandwich P Q
    (fun x => by rw [← hP, ← hQ]; exact h x)
  refine ⟨π, p, q, hp, hq, ?_, ?_⟩
  · intro x
    change U (reindex π x) - U (reindex π (-x)) = _
    rw [map_neg, hP, h₁]
    simp only [reindex_at, gap_eq, fstSum, sndSum]
  · intro x
    change V (reindex π x) - V (reindex π (-x)) = _
    rw [map_neg, hQ, h₂]
    simp only [reindex_at, gap_eq, fstSum, sndSum]

end Four

/-- The maximum of four independent variables is not the minimum of two
shallow functions, with arbitrary real ridge coefficients allowed. -/
theorem peak4_not_min {U V : (Fin 4 → ℝ) → ℝ} (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, MaxSaturation.peak x = min (U x) (V x)) : False := by
  obtain ⟨π,p,q,hp,_,hU,_⟩ := Four.normalize hu hv fun x => by
    rw [h x,h (-x)]
    exact Four.min_bounds _ _ _ _
  exact Four.min_impossible (hv.comp (Four.reindex π))
    (fun x => (Four.peak_reindex π x).symm.trans (h _)) (hU.high hp)

/-- Any two shallow functions with four-variable maximum as their upper
envelope are exactly the maxima of a partition into two pairs. -/
theorem peak4_max_pairs {U V : (Fin 4 → ℝ) → ℝ} (hu : Shallow U) (hv : Shallow V)
    (h : ∀ x, MaxSaturation.peak x = max (U x) (V x)) :
    ∃ π : Equiv.Perm (Fin 4),
      (∀ x, U x = max (x (π 0)) (x (π 1))) ∧
      (∀ x, V x = max (x (π 2)) (x (π 3))) := by
  obtain ⟨π,p,q,hp,hq,hU,hV⟩ := Four.normalize hu hv fun x => by
    rw [h x,h (-x)]
    exact Four.max_bounds _ _ _ _
  obtain ⟨u,v⟩ := Four.max_both (hu.comp (Four.reindex π)) (hv.comp (Four.reindex π))
    (fun x => (Four.peak_reindex π x).symm.trans (h _)) hU hV hp hq
  refine ⟨π, fun x => ?_, fun x => ?_⟩
  · have hx := u (fun i => x (π i))
    rwa [Four.reindex_back] at hx
  · have hx := v (fun i => x (π i))
    rwa [Four.reindex_back] at hx

end MaxFive
end
end

/- JetPeakRigid -/
section
noncomputable section
namespace MaxFive

/-- One free gate on four independent variables has positive output sign.
Its preactivation is a difference of two disjoint pair maxima. -/
theorem peak4_one_gate {R G : X4 → ℝ} {s : ℝ} (hr : Shallow R) (hg : Shallow G)
    (hs : s = 1 ∨ s = -1) (h : ∀ x, fullPeak x = R x + s * rel (G x)) :
    s = 1 ∧ ∃ π : Equiv.Perm (Fin 4), ∀ x, G x = pairDiff π x := by
  rcases hs with rfl | rfl
  · have he (x : X4) : MaxSaturation.peak x = max (R x + G x) (R x) := by
      change fullPeak x = _
      rw [h, one_mul]
      rcases le_total 0 (G x) with h' | h'
      · rw [rel_of_nonneg h', max_eq_left (by linarith)]
      · rw [rel_of_nonpos h', add_zero, max_eq_right (by linarith)]
    obtain ⟨π, ha, hb⟩ := peak4_max_pairs (hr.add hg) hr he
    refine ⟨rfl, π, fun x => ?_⟩
    rw [pairDiff, ← ha, ← hb]
    ring
  · exfalso
    apply peak4_not_min hr (hr.sub hg)
    intro x
    change fullPeak x = min (R x) (R x - G x)
    rw [h, neg_one_mul, ← sub_eq_add_neg]
    rcases le_total 0 (G x) with h' | h'
    · rw [rel_of_nonneg h', min_eq_right (by linarith)]
    · rw [rel_of_nonpos h', sub_zero, min_eq_left (by linarith)]

namespace AxisPair
variable {a : Gate} {i : Fin 5} {H : X4 → ℝ} {A B : Form X4}

theorem rigid_of_parts (hu : AxisPair a.g i H A B) {π : Equiv.Perm (Fin 4)}
    (hs : a.s = 1) (hb : a.b (e5 i) = 0)
    (hn : ∀ x, H x + A x - B x = pairDiff π x)
    (hp : Shallow (fun x => rel (H x + A x + B x))) : AxisRigid a i π := by
  obtain ⟨hH, hm⟩ := pairDiff_parts hu.even hn
  have hc := pairEven_changes π
  rw [← hH] at hc
  have hz : A + B = 0 := hu.shallow.rel_linear_zero hu.even hc.1 hc.2
    (by simpa only [LinearMap.add_apply, add_assoc] using hp)
  have hz' (x : X4) : A x + B x = 0 := LinearMap.congr_fun hz x
  have hpos : (fun x => H x + A x + B x) = pairEven π := by
    funext x
    rw [add_assoc, hz', add_zero, hH]
  have hneg := hu.neg
  rw [funext hn] at hneg
  have hpos' := hu.pos
  rw [hpos] at hpos'
  refine ⟨hs, hneg, hpos', fun x => ?_⟩
  have ha (u : X4) : a.b (insert5 i u) = pairMean π u := by
    rw [a.b_apply, hu.odd, ← hm, LinearMap.sub_apply]
    linarith only [hz' u]
  rw [← ha, insert5_drop5, map_sub, map_smul, hb, smul_zero, sub_zero]

end AxisPair

namespace Single
variable (m : Single) {i : Fin 5} {H : X4 → ℝ} {A B : Form X4}

/-- The negative axis by itself determines the sign and the pair partition. -/
theorem axis_negative (hu : AxisPair m.u.g i H A B) (hv : m.v.g (-e5 i) ≠ 0) :
    m.u.s = 1 ∧ ∃ π : Equiv.Perm (Fin 4), ∀ x, H x + A x - B x = pairDiff π x := by
  obtain ⟨K, P, Q, hr⟩ := m.sh.axis_pair i
  obtain ⟨J, C, D, hg⟩ := m.v.sh.axis_pair i
  have h₀ := (m.axis_zero i).resolve_right hv
  apply peak4_one_gate (hr.shallow_neg.add (hg.shallow_gate_neg hv)) hu.shallow_neg m.u.sign
  intro x
  have h := (m.axis_id hr hu hg).2 x
  rw [h₀, relJet_zero] at h
  exact h.trans (add_right_comm _ _ _)

/-- At the positive axis the other gate contributes only a shallow germ. -/
theorem axis_positive (hu : AxisPair m.u.g i H A B) (h₀ : m.u.g (e5 i) = 0)
    (hv : m.v.g (e5 i) ≠ 0) : Shallow (fun x => rel (H x + A x + B x)) := by
  obtain ⟨K, P, Q, hr⟩ := m.sh.axis_pair i
  obtain ⟨J, C, D, hg⟩ := m.v.sh.axis_pair i
  convert (hr.shallow_pos.add (hg.shallow_gate_pos hv)).mul (-m.u.s) using 1
  funext x
  have h := (m.axis_id hr hu hg).1 x
  rw [h₀, relJet_zero] at h
  rcases m.u.sign with hs | hs <;> rw [hs] at h ⊢ <;> linarith only [h]

theorem axis_rigid (i : Fin 5) (hup : m.u.g (e5 i) = 0) (hun : m.u.g (-e5 i) = 0)
    (hvp : m.v.g (e5 i) ≠ 0) (hvn : m.v.g (-e5 i) ≠ 0) :
    ∃ π : Equiv.Perm (Fin 4), AxisRigid m.u i π := by
  obtain ⟨_, _, _, hu⟩ := m.u.sh.axis_pair i
  obtain ⟨hs, π, hn⟩ := m.axis_negative hu hvn
  exact ⟨π, hu.rigid_of_parts hs (by rw [m.u.b_apply, hup, hun, sub_zero]) hn
    (m.axis_positive hu hup hvp)⟩

theorem axis_rigid_of_b (i : Fin 5) (hb : m.u.b (e5 i) = 0)
    (hvp : m.v.g (e5 i) ≠ 0) (hvn : m.v.g (-e5 i) ≠ 0) :
    ∃ π : Equiv.Perm (Fin 4), AxisRigid m.u i π := by
  have hn := (m.axis_zero i).resolve_right hvn
  rw [m.u.b_apply, hn, sub_zero] at hb
  exact m.axis_rigid i hb hn hvp hvn

end Single
end MaxFive
end
end

/- OneHorCore -/
section
noncomputable section
namespace MaxFive

theorem Shallow.jet_radial {E : Type} [AddCommGroup E] [Module ℝ E]
    {f D : E → ℝ} {z : E} (hf : Shallow f) (hd : Jet f z D) (u : E) (t : ℝ) :
    D (u + t • z) = D u + t * f z := by
  obtain ⟨_, _, _, hc, hp⟩ := hf.jet_pair z
  have ht : t • z ∈ ℝ ∙ z := Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)
  simp only [hd.unique hp.pos, hc.invariant _ _ ht, map_add, map_smul, smul_eq_mul, hp.pos_value]
  ring

theorem Shallow.jet_recover {f : X → ℝ} {D : X4 → ℝ} {i : Fin 5}
    (hf : Shallow f) (h₀ : f (e5 i) = 0) (hd : Jet (fun x => f (e5 i + insert5 i x)) 0 D) :
    Jet f (e5 i) (fun u => D (drop5 i u)) := by
  obtain ⟨H, hh, _⟩ := hf.jet (e5 i)
  have h : H = (fun u => D (drop5 i u)) := by
    funext u
    have he : H (insert5 i (drop5 i u)) = D (drop5 i u) :=
      congrFun ((hh.germ_comp (insert5 i)).unique hd) _
    rw [insert5_drop5, sub_eq_add_neg, ← neg_smul, hf.jet_radial hh, h₀, mul_zero, add_zero] at he
    exact he
  exact h ▸ hh

namespace OneHorizontal
variable {m : Single} (o : OneHorizontal m)

theorem Z_eq : o.C.Z = e5 (o.C.π 4) := by
  apply o.C.ext <;> simp [Chart.Z, Chart.x, Chart.raw, e5]

theorem u_signed (x : X) : m.u.signedB x =
    x (o.C.π 0) + x (o.C.π 1) - x (o.C.π 2) - x (o.C.π 3) := by
  obtain ⟨c, δ, s, t, z, rfl⟩ := o.C.x_surjective x
  have hu := o.hu c δ s t z
  rw [m.u.half_apply] at hu
  rw [o.C.x0, o.C.x1, o.C.x2, o.C.x3]
  linarith only [hu]

theorem u_half_Z : m.u.half o.C.Z = 0 := by
  rw [Chart.Z, o.hu, mul_zero]

theorem u_b_Z : m.u.b o.C.Z = 0 := by
  have h := (m.u.half_zero_iff o.C.Z).mp o.u_half_Z
  rw [m.u.signedB_apply] at h
  rcases m.u.sign with hs | hs <;> simpa [hs] using h

theorem v_zero : m.v.g o.C.Z = 0 ∨ m.v.g (-o.C.Z) = 0 := by
  by_contra! h
  have hb := o.u_b_Z
  rw [o.Z_eq] at hb h
  obtain ⟨π, hp⟩ := m.axis_rigid_of_b _ hb h.1 h.2
  have e := hp.signedB_abs (j := o.C.π 0) (by simp)
  rw [o.u_signed] at e
  norm_num [e5, Pi.single_apply] at e

theorem u_zero_of_v (hv : m.v.g (-o.C.Z) ≠ 0) :
    m.u.g o.C.Z = 0 ∧ m.u.g (-o.C.Z) = 0 := by
  have h := m.axis_zero (o.C.π 4)
  rw [← o.Z_eq] at h
  have hn := h.resolve_right hv
  have hb := o.u_b_Z
  rw [m.u.b_apply, hn, sub_zero] at hb
  exact ⟨hb, hn⟩

/-- If the second gate is nonzero at the negative end, the positive
germ of the first gate is determined by its odd form and a partition. -/
theorem u_jet_of_v (hv : m.v.g (-o.C.Z) ≠ 0) :
    m.u.s = 1 ∧ ∃ π, Jet m.u.g o.C.Z
      (fun x => m.u.b x + pairDiff π (-(drop5 (o.C.π 4) x))) := by
  have h₀ := (o.u_zero_of_v hv).1
  have hb := o.u_b_Z
  rw [o.Z_eq] at h₀ hb hv ⊢
  obtain ⟨H, A, B, hu⟩ := m.u.sh.axis_pair (o.C.π 4)
  obtain ⟨hs, π, hn⟩ := m.axis_negative hu hv
  have he : (fun x => H x + A x + B x) =
      (fun x => m.u.b (insert5 (o.C.π 4) x) + pairDiff π (-x)) := by
    funext x
    rw [m.u.b_apply, hu.odd, ← hn, hu.even, map_neg, map_neg]
    ring
  have hp := hu.pos
  rw [he] at hp
  have hj := m.u.sh.jet_recover h₀ hp
  refine ⟨hs, π, ?_⟩
  simpa only [insert5_drop5, map_sub, map_smul, hb, smul_zero, sub_zero] using hj

theorem axis_permutation : ∃ ρ : Equiv.Perm (Fin 4), ∀ j : Fin 4,
    (o.C.π 4).succAbove (ρ j) = o.C.π j.castSucc := by
  have hex (j : Fin 4) : ∃ k : Fin 4, (o.C.π 4).succAbove k = o.C.π j.castSucc :=
    Fin.exists_succAbove_eq (o.C.π.injective.ne (Fin.castSucc_lt_last j).ne)
  choose p hp using hex
  have hi : Function.Injective p := by
    intro i j h
    have he := hp i
    rw [h, hp j] at he
    exact Fin.castSucc_injective _ (o.C.π.injective he.symm)
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi, rfl⟩), hp⟩

end OneHorizontal
theorem Gate.jet_reflect {a : Gate} {U : X → ℝ} {z : X} (hj : Jet a.g z U) :
    Jet a.g (-z) (fun x => U (-x) + a.b x) := by
  have h : Jet a.g (- -z) U := by rwa [neg_neg]
  have he : (fun x => a.g (-x) + a.b x) = a.g := by
    funext x
    rw [a.b_apply]
    ring
  have h' := h.comp_neg.add (Jet.lin a.b)
  rw [he] at h'
  exact h'

theorem Gate.jet_of_even {a : Gate} {F : X → ℝ} {z : X} (hj : Jet a.E z F) :
    Jet a.g z (fun x => F x + a.s * a.half x) := by
  have h := hj.add ((Jet.lin a.half).mul a.s)
  rw [← funext a.g_eq] at h
  exact h

theorem Single.rel_shallow_pos (m : Single) {i : Fin 5} {U : X → ℝ}
    (hu : Jet m.u.g (e5 i) U) (h₀ : m.u.g (e5 i) = 0) (hv : m.v.g (e5 i) ≠ 0) :
    Shallow (fun x => rel (U x)) := by
  obtain ⟨R, hr, sr⟩ := m.sh.jet (e5 i)
  obtain ⟨V, hg, sg⟩ := m.v.jet_of_ne hv
  have hj : Jet (fun x => m.R x + m.u.val x + m.v.val x) (e5 i)
      (fun x => R x + m.u.s * rel (U x) + V x) :=
    (hr.add ((hu.rel_of_zero h₀).mul m.u.s)).add hg
  rw [← funext m.eq] at hj
  have hc (x : X) : x i = R x + m.u.s * rel (U x) + V x :=
    congrFun ((Jet.peak5_e i).unique hj) x
  convert (((Shallow.lin (LinearMap.proj i : Form X)).sub sr).sub sg).mul m.u.s using 1
  funext u
  change rel (U u) = m.u.s * (u i - R u - V u)
  rw [hc u]
  rcases m.u.sign with hs | hs <;> rw [hs] <;> ring

def relOdd (G : X → ℝ) (x : X) := rel (G x) - rel (G (-x))

theorem Single.zero_germs (m : Single) {z : X} {U V D : X → ℝ}
    (hd : Jet peak5 z D) (hu : Jet m.u.g z U) (hv : Jet m.v.g z V)
    (ha : m.u.g z = 0) (hb : m.v.g z = 0) :
    ∃ L : Form X, ∀ x, D x - D (-x) = L x + m.u.s * relOdd U x + m.v.s * relOdd V x := by
  obtain ⟨R, hr, sr⟩ := m.sh.jet z
  obtain ⟨L, hL⟩ := sr.odd
  have h : Jet (fun x => m.R x + m.u.val x + m.v.val x) z
      (fun x => R x + m.u.s * rel (U x) + m.v.s * rel (V x)) :=
    (hr.add ((hu.rel_of_zero ha).mul m.u.s)).add ((hv.rel_of_zero hb).mul m.v.s)
  rw [← funext m.eq] at h
  refine ⟨L, fun x => ?_⟩
  simp only [hd.unique h, relOdd, ← hL]
  ring

namespace OneHorizontal
variable {m : Single} (o : OneHorizontal m)

theorem step (s t r : ℝ) :
    o.C.x 0 r s t 0 = o.C.x 0 0 s t 0 + r • o.C.D := by
  rw [Chart.D, ← o.C.x_smul, ← o.C.x_add]
  simp

theorem step_neg (s t r : ℝ) :
    -o.C.x 0 r s t 0 = -o.C.x 0 0 s t 0 + r • (-o.C.D) := by
  rw [o.step s t r, neg_add, smul_neg]

theorem shell (δ s t : ℝ) :
    fullPeak (drop5 (o.C.π 4) (o.C.x 0 δ s t 0)) = max (δ + |s|) (-δ + |t|) := by
  obtain ⟨ρ, hρ⟩ := o.axis_permutation
  let x := drop5 (o.C.π 4) (o.C.x 0 δ s t 0)
  have h (j : Fin 4) : x (ρ j) = ![δ+s, δ-s, -δ+t, -δ-t] j := by
    rw [show x (ρ j) = _ from drop5_apply (o.C.π 4) (o.C.x 0 δ s t 0) (ρ j), hρ]
    fin_cases j <;> simp [Chart.x, Chart.raw]
  have e : fullPeak x = max (max (δ+s) (δ-s)) (max (-δ+t) (-δ-t)) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro k _
      obtain ⟨j, rfl⟩ := ρ.surjective k
      rw [h]
      fin_cases j
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · have hle (j : Fin 4) := (h j).symm.trans_le (fullPeak_ge x (ρ j))
      exact max_le (max_le (hle 0) (hle 1)) (max_le (hle 2) (hle 3))
  simpa only [sub_eq_add_neg, max_add_add_left, abs_eq_max_neg] using e

theorem shell_neg (δ s t : ℝ) :
    fullPeak (drop5 (o.C.π 4) (-o.C.x 0 δ s t 0)) = max (-δ + |s|) (δ + |t|) := by
  rw [o.C.x_neg, neg_zero, o.shell, neg_neg, abs_neg, abs_neg]

end OneHorizontal
end MaxFive
end
end

/- FlatAxis -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.OneHorizontal

variable {m : Single} (o : OneHorizontal m)

theorem axis_bound (s t : ℝ) : |o.C.α*s + o.C.β*t| ≤ max |s| |t| := by
  let D := max |s| |t|
  calc
    _ ≤ |o.C.α*s| + |o.C.β*t| := abs_add_le _ _
    _ = |o.C.α| * |s| + |o.C.β| * |t| := by rw [abs_mul, abs_mul]
    _ ≤ |o.C.α| * D + |o.C.β| * D := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ = (|o.C.α| + |o.C.β|) * D := (add_mul _ _ _).symm
    _ ≤ D := mul_le_of_le_one_left ((abs_nonneg s).trans (le_max_left _ _)) o.C.diamond

theorem axis_peak_neg (s t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    peak5 (-o.C.x 0 0 s t z) = max |s| |t| := by
  rw [o.C.peak_neg_x]
  simp only [neg_zero, zero_add]
  exact max_eq_left (by linarith only [hz, (abs_le.mp (o.axis_bound s t)).1])

theorem axis_odd (s t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    peak5 (o.C.x 0 0 s t z) - peak5 (-o.C.x 0 0 s t z) =
      rel (z + o.C.α*s + o.C.β*t - max |s| |t|) := by
  rw [o.axis_peak_neg s t hz, o.C.peak_x]
  simp only [neg_zero, zero_add]
  rcases le_total (z + o.C.α*s + o.C.β*t) (max |s| |t|) with h | h
  · rw [max_eq_left h, sub_self, rel_of_nonpos (sub_nonpos.mpr h)]
  · rw [max_eq_right h, rel_of_nonneg (sub_nonneg.mpr h)]

theorem axis_eq (s t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    rel (z + o.C.α*s + o.C.β*t - max |s| |t|) =
      m.center o.C.Z * z + psi (m.v.E (o.C.x 0 0 s t z)) (o.k*z) := by
  rw [← o.axis_odd s t hz, m.odd_v _ (by rw [o.hu, mul_zero]), o.hc, o.hv]
  simp

private theorem axis_origin :
    1 = m.center o.C.Z + psi (m.v.E o.C.Z) o.k := by
  simpa [Chart.Z, rel] using o.axis_eq 0 0 zero_le_one

private theorem axis_corner {q : ℝ} (hq : 0 < q) (he : q = 1 + o.C.α + o.C.β) :
    0 = m.center o.C.Z * q + psi (m.v.E (o.C.x 0 0 (-1) (-1) q)) (o.k*q) := by
  have h := o.axis_eq (-1) (-1) hq.le
  have h0 : q + o.C.α*(-1) + o.C.β*(-1) - max |(-1:ℝ)| |(-1:ℝ)| = 0 := by
    norm_num
    linarith
  rw [h0, rel_of_nonpos le_rfl] at h
  exact h

private theorem axis_shift (s t z ds dt : ℝ) (r : ℝ) :
    o.C.x 0 0 s t z + r • o.C.x 0 0 ds dt 0 =
      o.C.x 0 0 (s+r*ds) (t+r*dt) z := by
  rw [← o.C.x_smul, ← o.C.x_add]
  simp

private theorem small_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin

private theorem small_mul (a : ℝ) :
    Tendsto (fun r : ℝ => r*a) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ht.mul (tendsto_const_nhds (x := a))

private theorem axis_derivative {q : ℝ} (hq : 0 < q) (he : q = 1 + o.C.α + o.C.β)
    (hi : |m.center o.C.Z*q| < o.k*q) {D : X → ℝ}
    (hj : Jet m.v.E (o.C.x 0 0 (-1) (-1) q) D) (s t : ℝ) :
    D (o.C.x 0 0 s t 0) = rel (o.C.α*s + o.C.β*t + min s t) := by
  let L := m.center o.C.Z * q
  let a := rel (o.C.α*s + o.C.β*t + min s t)
  let z := o.C.x 0 0 (-1) (-1) q
  have hz : psi (m.v.E z) (o.k*q) = -L := by
    change psi (m.v.E (o.C.x 0 0 (-1) (-1) q)) (o.k*q) = -(m.center o.C.Z * q)
    linarith only [o.axis_corner hq he]
  have hz' : m.v.E z = -L := by
    rw [← hz, psi_inner (show |psi (m.v.E z) (o.k*q)| < o.k*q by rw [hz, abs_neg]; exact hi)]
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, |r*a-L| < o.k*q := by
    have ht : Tendsto (fun r : ℝ => |r*a-L|) (𝓝[>] 0) (𝓝 |0-L|) :=
      ((small_mul a).sub tendsto_const_nhds).abs
    exact ht.eventually_lt_const (by simpa [L] using hi)
  obtain ⟨r, hr, hr₁, hr₂, hh', hj'⟩ :=
    (small_pos.and (((small_mul s).eventually_lt_const zero_lt_one).and
      (((small_mul t).eventually_lt_const zero_lt_one).and (hh.and (hj (o.C.x 0 0 s t 0)))))).exists
  have hmax : max |-1+r*s| |-1+r*t| = 1-r*min s t := by
    rw [abs_of_nonpos (by linarith only [hr₁]), abs_of_nonpos (by linarith only [hr₂])]
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_left (by linarith only [mul_le_mul_of_nonneg_left h hr.le])]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith only [mul_le_mul_of_nonneg_left h hr.le])]
      ring
  have hrA : rel (q + o.C.α*(-1+r*s) + o.C.β*(-1+r*t) - max |-1+r*s| |-1+r*t|) = r*a := by
    rw [hmax, show q + o.C.α*(-1+r*s) + o.C.β*(-1+r*t) - (1-r*min s t) =
          r * (o.C.α*s + o.C.β*t + min s t) by rw [he]; ring]
    unfold a rel
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
  have hc := o.axis_eq (-1+r*s) (-1+r*t) hq.le
  rw [hrA, ← o.axis_shift] at hc
  change r*a = L + psi (m.v.E (z + r • o.C.x 0 0 s t 0)) (o.k*q) at hc
  have hi' : |psi (m.v.E (z + r • o.C.x 0 0 s t 0)) (o.k*q)| < o.k*q := by
    rwa [show psi (m.v.E (z + r • o.C.x 0 0 s t 0)) (o.k*q) = r*a-L by linarith only [hc]]
  change m.v.E (z + r • o.C.x 0 0 s t 0) = m.v.E z + r * D (o.C.x 0 0 s t 0) at hj'
  rw [psi_inner hi', hj', hz'] at hc
  exact mul_left_cancel₀ hr.ne' (show r * D (o.C.x 0 0 s t 0) = r*a by linarith only [hc])

private theorem exclude_interior {q : ℝ} (hq : 0 < q) (he : q = 1 + o.C.α + o.C.β)
    (hi : |m.center o.C.Z*q| < o.k*q) : False := by
  obtain ⟨D, hj, hd⟩ := m.v.E_shallow.jet (o.C.x 0 0 (-1) (-1) q)
  obtain ⟨p, hp⟩ := hd.odd
  have hpos (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      p (o.C.x 0 0 s t 0) = o.C.α*s + o.C.β*t + min s t := by
    have h₁ : 0 ≤ o.C.α*s + o.C.β*t + min s t := add_nonneg
      (add_nonneg (mul_nonneg o.C.alpha_nonneg hs) (mul_nonneg o.C.beta_nonneg ht)) (le_min hs ht)
    have h₂ : o.C.α*(-s) + o.C.β*(-t) + min (-s) (-t) ≤ 0 :=
      show _ from add_nonpos (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos o.C.alpha_nonneg (neg_nonpos.mpr hs))
        (mul_nonpos_of_nonneg_of_nonpos o.C.beta_nonneg (neg_nonpos.mpr ht)))
        ((min_le_left _ _).trans (neg_nonpos.mpr hs))
    rw [← hp, o.axis_derivative hq he hi hj, o.C.x_neg, neg_zero,
      o.axis_derivative hq he hi hj, rel_of_nonneg h₁, rel_of_nonpos h₂, sub_zero]
  have h₁ := hpos 1 0 zero_le_one le_rfl
  have h₂ := hpos 0 1 le_rfl zero_le_one
  have h₃ := hpos 1 1 zero_le_one zero_le_one
  norm_num [o.C.x_expand] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

/-- The zero plateau saturates the lower clipping bound. -/
theorem center_Z : m.center o.C.Z = o.k := by
  let q := 1 + o.C.α + o.C.β
  have hq : 0 < q := by dsimp [q]; linarith only [o.C.alpha_nonneg, o.C.beta_nonneg]
  have htop := psi_le (m.v.E o.C.Z) o.k
  rw [abs_of_pos o.hk] at htop
  have hl : -o.k < m.center o.C.Z := by linarith only [htop, o.axis_origin]
  have hbot := neg_le_psi (m.v.E (o.C.x 0 0 (-1) (-1) q)) (o.k*q)
  rw [abs_of_pos (mul_pos o.hk hq)] at hbot
  have hu : m.center o.C.Z ≤ o.k := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [hbot, o.axis_corner hq rfl]
  by_contra hn
  apply o.exclude_interior hq rfl
  rw [abs_lt, ← neg_mul]
  exact ⟨mul_lt_mul_of_pos_right hl hq, mul_lt_mul_of_pos_right (lt_of_le_of_ne hu hn) hq⟩

theorem k_ge : 1/2 ≤ o.k := by
  have h := o.axis_origin
  rw [o.center_Z] at h
  have ht := psi_le (m.v.E o.C.Z) o.k
  rw [abs_of_pos o.hk] at ht
  linarith only [h, ht]

theorem axis_clip (s t : ℝ) :
    rel (1 + o.C.α*s + o.C.β*t - max |s| |t|) =
      o.k + psi (m.v.E (o.C.x 0 0 s t 1)) o.k := by
  simpa only [o.center_Z, mul_one] using o.axis_eq s t zero_le_one

private theorem max_s_of_axis_eq {s t : ℝ}
    (h : o.C.α*s + o.C.β*t = max |s| |t|) : s = max |s| |t| := by
  let D := max |s| |t|
  have hs : s ≤ D := (le_abs_self s).trans (le_max_left _ _)
  have ht : t ≤ D := (le_abs_self t).trans (le_max_right _ _)
  have hd : 0 ≤ D := (abs_nonneg s).trans (le_max_left _ _)
  change o.C.α*s + o.C.β*t = D at h
  change s = D
  rcases eq_or_lt_of_le o.C.alpha_nonneg with hα | hα
  · have hβ : o.C.β = 0 := by linarith only [hα, o.C.beta_nonneg, o.C.beta_le_alpha]
    rw [← hα, hβ, zero_mul, zero_mul, zero_add] at h
    have hs' : |s| ≤ D := le_max_left _ _
    exact le_antisymm hs (by linarith only [h, hs', neg_le_abs s])
  by_contra hne
  have h₁ := mul_lt_mul_of_pos_left (lt_of_le_of_ne hs hne) hα
  have h₂ := mul_le_mul_of_nonneg_left ht o.C.beta_nonneg
  have h₃ := mul_le_mul_of_nonneg_right o.C.sum_le hd
  linarith only [h, h₁, h₂, h₃]

/-- At a saturated upper value the even input cannot exceed the clipping
threshold. An excess would persist after increasing the first coordinate. -/
theorem vE_le (s t : ℝ) : m.v.E (o.C.x 0 0 s t 1) ≤ o.k := by
  by_contra! he
  have h := o.axis_clip s t
  rw [psi_of_ge o.hk.le he.le] at h
  have hmax : o.C.α*s + o.C.β*t = max |s| |t| := by
    have ht := (abs_le.mp (o.axis_bound s t)).2
    by_contra hn
    have hh : rel (1 + o.C.α*s + o.C.β*t - max |s| |t|) < 1 :=
      max_lt zero_lt_one (by linarith only [lt_of_le_of_ne ht hn])
    linarith only [h, hh, o.k_ge]
  have hs := o.max_s_of_axis_eq hmax
  let x := o.C.x 0 0 s t 1
  have ht : Tendsto (fun c : ℝ => x + c • o.C.S) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun c : ℝ => x + c • o.C.S) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [ContinuousWithinAt] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, o.k < m.v.E (x + c • o.C.S) :=
    (m.v.E_shallow.cont.continuousAt.tendsto.comp ht).eventually_const_lt he
  obtain ⟨c, hc, hE⟩ := (small_pos.and hp).exists
  dsimp only [x, Chart.S] at hE
  rw [o.axis_shift, mul_one, mul_zero, add_zero] at hE
  have hh := o.axis_clip (s+c) t
  rw [psi_of_ge o.hk.le hE.le] at hh
  have h₁ : s+c ≤ max |s+c| |t| := (le_abs_self _).trans (le_max_left _ _)
  have h₂ : o.C.α*c < c := mul_lt_of_lt_one_left hc o.reg
  have hlt : rel (1 + o.C.α*(s+c) + o.C.β*t - max |s+c| |t|) < 1 :=
    max_lt zero_lt_one (by linarith only [hmax, hs, h₁, h₂])
  linarith only [hlt, hh, o.k_ge]

theorem vE_positive {s t : ℝ} (h : max |s| |t| < 1 + o.C.α*s + o.C.β*t) :
    m.v.E (o.C.x 0 0 s t 1) = 1 - o.k + o.C.α*s + o.C.β*t - max |s| |t| := by
  have he := o.axis_clip s t
  rw [rel_of_nonneg (sub_nonneg.mpr h.le)] at he
  have hbot : -o.k ≤ m.v.E (o.C.x 0 0 s t 1) := by
    by_contra! hh
    rw [psi_of_le o.hk.le hh.le] at he
    linarith only [h, he]
  rw [psi_of_abs_le (abs_le.mpr ⟨hbot, o.vE_le s t⟩)] at he
  linarith only [he]

theorem vE_Z : m.v.E o.C.Z = 1 - o.k := by
  simpa [Chart.Z] using o.vE_positive (s := 0) (t := 0) (by norm_num)

theorem vg_Z : m.v.g o.C.Z = 1-o.k + m.v.s * o.k := by
  rw [m.v.g_eq, o.vE_Z, Chart.Z, o.hv]
  ring

theorem vg_neg_Z : m.v.g (-o.C.Z) = 1-o.k - m.v.s * o.k := by
  rw [m.v.g_neg_eq, o.vE_Z, Chart.Z, o.hv]
  ring

theorem vE_max (s t : ℝ) :
    max |m.v.E (o.C.x 0 0 s t 1)| o.k =
      rel (1 + o.C.α*s + o.C.β*t - max |s| |t|) - m.v.E (o.C.x 0 0 s t 1) := by
  rw [o.axis_clip]
  let E := m.v.E (o.C.x 0 0 s t 1)
  change max |E| o.k = o.k + psi E o.k - E
  rcases le_total (-o.k) E with h | h
  · have he : |E| ≤ o.k := abs_le.mpr ⟨h, o.vE_le s t⟩
    rw [psi_of_abs_le he, max_eq_right he]
    ring
  · rw [psi_of_le o.hk.le h, abs_of_nonpos (h.trans (neg_nonpos.mpr o.hk.le)),
      max_eq_left (by linarith only [h])]
    ring

theorem vE_width (s t : ℝ) :
    let x := o.C.x 0 0 s t 1
    max |m.v.E x| o.k = (peak5 x - peak5 (-x)) - m.v.E x := by
  dsimp only
  rw [o.axis_odd s t zero_le_one, o.vE_max]

/-- The identity at the upper endpoint makes the entire radial formula valid
even for directions on an edge of the diamond. -/
theorem vE_axis_all (s t : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, m.v.E (o.C.x 0 0 (c*s) (c*t) 1) =
      1-o.k + c*(o.C.α*s+o.C.β*t-max |s| |t|) := by
  have h := (small_mul (o.C.α*s+o.C.β*t-max |s| |t|)).eventually_const_lt
    (show (-1:ℝ) < 0 by norm_num)
  filter_upwards [small_pos, h] with c hc ht
  have he : max |c*s| |c*t| = c * max |s| |t| := by
    rw [abs_mul, abs_mul, abs_of_pos hc, mul_max_of_nonneg _ _ hc.le]
  rw [o.vE_positive (by rw [he]; linarith only [ht]), he]
  ring

theorem vE_axis {s t : ℝ} (_h : |o.C.α*s+o.C.β*t| < max |s| |t|) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, m.v.E (o.C.x 0 0 (c*s) (c*t) 1) =
      1-o.k + c*(o.C.α*s+o.C.β*t-max |s| |t|) := o.vE_axis_all s t

theorem vE_neg_axis_all (s t : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, m.v.E (o.C.x 0 0 (c*s) (c*t) (-1)) =
      1-o.k + c*(-(o.C.α*s+o.C.β*t)-max |s| |t|) := by
  filter_upwards [o.vE_axis_all (-s) (-t)] with c h
  rw [← m.v.E_even, o.C.x_neg]
  simpa only [neg_zero, neg_neg, abs_neg, mul_neg, neg_add] using h

end MaxFive.OneHorizontal
end
end

/- OneHorEnds -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive

def OneHor.gap (r s t : ℝ) := max (r + |s|) (-r + |t|) - max (-r + |s|) (r + |t|)

namespace OneHorizontal
variable {m : Single} (o : OneHorizontal m)

theorem k_half : o.k = 1/2 := by
  have h := o.v_zero
  rw [o.vg_Z, o.vg_neg_Z] at h
  rcases m.v.sign with hs | hs <;> rw [hs] at h <;> rcases h with h | h <;> linarith only [h]

theorem u_b_x (r s t : ℝ) : m.u.b (o.C.x 0 r s t 0) = m.u.s * (4*r) := by
  have h := o.hu 0 r s t 0
  rw [m.u.half_apply, m.u.signedB_apply] at h
  rcases m.u.sign with hs | hs <;> rw [hs] at h ⊢ <;> linarith only [h]

theorem v_b_plane (s t : ℝ) : m.v.b (o.C.x 0 0 s t 0) = 0 := by
  have h := o.hv 0 0 s t 0
  rw [m.v.half_apply, m.v.signedB_apply] at h
  rcases m.v.sign with hs | hs <;> rw [hs] at h <;> linarith only [h]

theorem step_tendsto (s t : ℝ) :
    Tendsto (fun r : ℝ => o.C.x 0 r s t 0) (𝓝 0) (𝓝 (o.C.x 0 0 s t 0)) := by
  rw [show (fun r : ℝ => o.C.x 0 r s t 0) =
    (fun r : ℝ => o.C.x 0 0 s t 0 + r • o.C.D) from funext (o.step s t)]
  simpa using (tendsto_const_nhds (x := o.C.x 0 0 s t 0)).add
    ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := o.C.D)))

theorem v_axis_jet {V : X → ℝ} (hv : Jet m.v.g o.C.Z V) (s t : ℝ) :
    V (o.C.x 0 0 s t 0) = o.C.α*s + o.C.β*t - max |s| |t| := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r, hr, h, he⟩ := (hp.and ((hv (o.C.x 0 0 s t 0)).and (o.vE_axis_all s t))).exists
  have hx : o.C.Z + r • o.C.x 0 0 s t 0 = o.C.x 0 0 (r*s) (r*t) 1 := by
    rw [Chart.Z, ← o.C.x_smul, ← o.C.x_add]
    simp
  rw [hx, m.v.g_eq, he, o.hv, o.vg_Z] at h
  apply mul_left_cancel₀ hr.ne'
  linarith only [h]

private theorem vanish_near {G : X → ℝ} (hg : Shallow G) {s t : ℝ}
    (hp : G (o.C.x 0 0 s t 0) < 0) (hn : G (-o.C.x 0 0 s t 0) < 0) :
    ∀ᶠ r : ℝ in 𝓝 0, relOdd G (o.C.x 0 r s t 0) = 0 := by
  have ht := o.step_tendsto s t
  filter_upwards [((hg.cont.continuousAt).tendsto.comp ht).eventually_lt_const hp,
    ((hg.cont.continuousAt).tendsto.comp ht.neg).eventually_lt_const hn] with r hr hr'
  dsimp only [Function.comp_apply] at hr hr'
  rw [relOdd, rel_of_nonpos hr.le, rel_of_nonpos hr'.le, sub_zero]

private theorem v_clear {V : X → ℝ} (hv : Jet m.v.g o.C.Z V) {s t : ℝ}
    (hi : |o.C.α*s + o.C.β*t| < max |s| |t|) :
    ∀ᶠ r : ℝ in 𝓝 0, relOdd V (o.C.x 0 r s t 0) = 0 ∧
      relOdd (fun x => V (-x) + m.v.b x) (o.C.x 0 r s t 0) = 0 := by
  have hp : V (o.C.x 0 0 s t 0) < 0 := by
    rw [o.v_axis_jet hv]
    linarith only [(abs_lt.mp hi).2]
  have hn : V (-o.C.x 0 0 s t 0) < 0 := by
    rw [o.C.x_neg, neg_zero, o.v_axis_jet hv, abs_neg, abs_neg]
    linarith only [(abs_lt.mp hi).1]
  have hs := m.v.sh.of_jet hv
  refine (o.vanish_near hs hp hn).and (o.vanish_near (hs.neg_input.add (.lin m.v.b)) ?_ ?_)
  · rw [o.v_b_plane, add_zero]
    exact hn
  · rw [neg_neg, map_neg, o.v_b_plane, neg_zero, add_zero]
    exact hp

/-- For the negative second coefficient, the positive end gives a linear
odd part for the rectified first germ on the strict interior. -/
theorem upper_end (hs : m.v.s = -1) :
    ∃ (π : Equiv.Perm (Fin 4)) (L : Form X), ∀ s t : ℝ,
      |o.C.α*s + o.C.β*t| < max |s| |t| →
      ∀ᶠ r : ℝ in 𝓝 0, let x := o.C.x 0 r s t 0
        rel (4*r + pairDiff π (-(drop5 (o.C.π 4) x))) -
        rel (-4*r + pairDiff π (drop5 (o.C.π 4) x)) = L x := by
  have hneg : m.v.g (-o.C.Z) ≠ 0 := by rw [o.vg_neg_Z, o.k_half, hs]; norm_num
  have hpos : m.v.g o.C.Z = 0 := by rw [o.vg_Z, o.k_half, hs]; norm_num
  obtain ⟨hsu, π, hu⟩ := o.u_jet_of_v hneg
  obtain ⟨V, hv, _⟩ := m.v.sh.jet o.C.Z
  have hd : Jet peak5 o.C.Z (fun x => x (o.C.π 4)) := by rw [o.Z_eq]; exact Jet.peak5_e _
  obtain ⟨L, hl⟩ := m.zero_germs hd hu hv (o.u_zero_of_v hneg).1 hpos
  refine ⟨π, (2 : ℝ) • (LinearMap.proj (o.C.π 4) : Form X) - L, fun s t hi => ?_⟩
  filter_upwards [o.v_clear hv hi] with r hr
  dsimp only
  have h := hl (o.C.x 0 r s t 0)
  rw [hr.1, hsu, one_mul, relOdd, map_neg, map_neg, neg_neg, o.u_b_x, hsu, one_mul,
    Pi.neg_apply, ← neg_mul] at h
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  linarith only [h]

/-- For the positive second coefficient, the positive end is shallow.
The negative end retains a single rectified germ on the strict interior. -/
theorem lower_end (hs : m.v.s = 1) {G : X → ℝ} (hg : Jet m.u.g o.C.Z G)
    (h₀ : m.u.g o.C.Z = 0) :
    Shallow (fun x => rel (G x)) ∧
    ∃ L : Form X, ∀ s t : ℝ, |o.C.α*s + o.C.β*t| < max |s| |t| →
      ∀ᶠ r : ℝ in 𝓝 0, let x := o.C.x 0 r s t 0
        OneHor.gap r s t = L x + m.u.s * (rel (G (-x) + m.u.b x) - rel (G x - m.u.b x)) := by
  have hneg : m.v.g (-o.C.Z) = 0 := by rw [o.vg_neg_Z, o.k_half, hs]; norm_num
  have hpos : m.v.g o.C.Z ≠ 0 := by rw [o.vg_Z, o.k_half, hs]; norm_num
  have hn : m.u.g (-o.C.Z) = 0 := by
    have hb := o.u_b_Z
    rw [m.u.b_apply, h₀] at hb
    linarith only [hb]
  constructor
  · rw [o.Z_eq] at hg h₀ hpos
    exact m.rel_shallow_pos hg h₀ hpos
  obtain ⟨V, hv, _⟩ := m.v.sh.jet o.C.Z
  have hd : Jet peak5 (-o.C.Z) (fun x => fullPeak (drop5 (o.C.π 4) x)) := by
    rw [o.Z_eq]
    exact Jet.peak5_neg_e _
  obtain ⟨L, hl⟩ := m.zero_germs hd (Gate.jet_reflect hg) (Gate.jet_reflect hv) hn hneg
  refine ⟨L, fun s t hi => ?_⟩
  filter_upwards [o.v_clear hv hi] with r hr
  dsimp only
  have h := hl (o.C.x 0 r s t 0)
  rw [hr.2, mul_zero, add_zero, o.shell, o.shell_neg, relOdd, neg_neg, map_neg, ← sub_eq_add_neg] at h
  exact h

end OneHorizontal
end MaxFive
end
end

/- OneHorSpike -/
section
noncomputable section
namespace MaxFive.OneHor

/-- One coordinate at the top, one at the bottom, and the other two tied. -/
structure Spike (x : X4) (i j : Fin 4) (r : ℝ) : Prop where
  ne : i ≠ j
  top : x i = 1 + r
  bot : x j = -1 + r
  mid : ∀ k, k ≠ i → k ≠ j → x k = -r

namespace Spike
variable {x : X4} {i j a b : Fin 4} {r : ℝ}

theorem neg (h : Spike x i j r) : Spike (-x) j i (-r) := by
  refine ⟨h.ne.symm, ?_, ?_, fun k h₁ h₂ => ?_⟩
  · rw [Pi.neg_apply, h.bot]; ring
  · rw [Pi.neg_apply, h.top]; ring
  · rw [Pi.neg_apply, h.mid k h₂ h₁]

private theorem top_ge (h : Spike x i j r) (hr : |r| < 1/8) (k : Fin 4) :
    x k ≤ 1+r := by
  by_cases ha : k = i
  · rw [ha, h.top]
  by_cases hb : k = j
  · rw [hb, h.bot]; linarith
  rw [h.mid k ha hb]
  linarith [(abs_lt.mp hr).1]

private theorem mid_ge (h : Spike x i j r) (hr : |r| < 1/8) {k : Fin 4} (ha : k ≠ i) :
    x k ≤ -r := by
  by_cases hb : k = j
  · rw [hb, h.bot]; linarith [(abs_lt.mp hr).2]
  rw [h.mid k ha hb]

private theorem top_pair (h : Spike x i j r) (hr : |r| < 1/8) (ha : i = a ∨ i = b) :
    max (x a) (x b) = 1+r := by
  rcases ha with rfl | rfl
  · rw [h.top, max_eq_left (h.top_ge hr _)]
  · rw [h.top, max_eq_right (h.top_ge hr _)]

private theorem mid_pair (h : Spike x i j r) (hr : |r| < 1/8) (hab : a ≠ b)
    (ha : ¬ (i = a ∨ i = b)) : max (x a) (x b) = -r := by
  have h₁ : a ≠ i := fun e => ha (Or.inl e.symm)
  have h₂ : b ≠ i := fun e => ha (Or.inr e.symm)
  by_cases hj : a = j
  · rw [h.mid b h₂ (by intro e; exact hab (hj.trans e.symm)), max_eq_right (h.mid_ge hr h₁)]
  · rw [h.mid a h₁ hj, max_eq_left (h.mid_ge hr h₂)]

end Spike

def score (π : Equiv.Perm (Fin 4)) (i : Fin 4) : ℝ :=
  if i = π 0 ∨ i = π 1 then 1 else 0

private lemma side_iff (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (i = π 2 ∨ i = π 3) ↔ ¬ (i = π 0 ∨ i = π 1) := by
  obtain ⟨k, rfl⟩ := π.surjective i
  fin_cases k <;> simp

theorem Spike.rectify {x : X4} {i j : Fin 4} {r c : ℝ} (h : Spike x i j r)
    (π : Equiv.Perm (Fin 4)) (hr : |r| < 1/8) (hc : |c| < 1/2) :
    rel (c + pairDiff π x) = score π i * (1 + 2*r + c) := by
  obtain ⟨ha, hb⟩ := abs_lt.mp hr
  obtain ⟨hd, he⟩ := abs_lt.mp hc
  by_cases hi : i = π 0 ∨ i = π 1
  · have hn : ¬(i = π 2 ∨ i = π 3) := fun e => (side_iff π i).mp e hi
    rw [score, ite_eq_left hi, pairDiff, h.top_pair hr hi,
      h.mid_pair hr (by simp) hn, rel_of_nonneg (by linarith)]
    ring
  · rw [score, ite_eq_right hi, pairDiff, h.mid_pair hr (by simp) hi,
      h.top_pair hr ((side_iff π i).mpr hi), rel_of_nonpos (by linarith), zero_mul]

theorem Spike.diff {x : X4} {i j : Fin 4} {r d : ℝ} (h : Spike x i j r)
    (π : Equiv.Perm (Fin 4)) (hr : |r| < 1/8) (hd : |d| < 1/2) :
    rel (d + pairDiff π (-x)) - rel (-d + pairDiff π x) =
      score π j - score π i + (score π i + score π j) * (d - 2*r) := by
  rw [h.neg.rectify π (by rwa [abs_neg]) hd, h.rectify π hr (by rwa [abs_neg])]
  ring

private theorem score_bounds (π : Equiv.Perm (Fin 4)) (j : Fin 4) :
    0 ≤ score π j ∧ score π j ≤ 1 := by
  unfold score
  split <;> norm_num

private theorem score_gap (π : Equiv.Perm (Fin 4)) (j : Fin 4) (h : score π j < 1) :
    score π j = 0 := by
  unfold score at h ⊢
  split <;> simp_all

/-- The same two winning coordinates cannot give equal slopes in the
two tests: the possible nonzero slopes are 2 or 4 versus 6 or 12. -/
theorem scores_ne (π ρ : Equiv.Perm (Fin 4)) :
    (score π (ρ 0) + score π (ρ 1)) * 2 ≠ (score π (ρ 2) + score π (ρ 3)) * 6 := by
  intro h
  have h₀ := score_bounds π (ρ 0)
  have h₁ := score_bounds π (ρ 1)
  have h₂ := score_bounds π (ρ 2)
  have h₃ := score_bounds π (ρ 3)
  have a₂ := score_gap π (ρ 2) (by linarith)
  have a₃ := score_gap π (ρ 3) (by linarith)
  have a₀ : score π (ρ 0) = 0 := by linarith
  have a₁ : score π (ρ 1) = 0 := by linarith
  have hz (j : Fin 4) : score π (ρ j) = 0 := by
    fin_cases j
    · exact a₀
    · exact a₁
    · exact a₂
    · exact a₃
  have he := hz (ρ.symm (π 0))
  simp [score] at he

end MaxFive.OneHor
end
end

/- OneHorNeg -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.OneHorizontal
open OneHor
variable {m : Single} (o : OneHorizontal m)

private theorem test_s {ρ : Equiv.Perm (Fin 4)}
    (hρ : ∀ j : Fin 4, (o.C.π 4).succAbove (ρ j) = o.C.π j.castSucc) (r : ℝ) :
    Spike (drop5 (o.C.π 4) (o.C.x 0 r 1 0 0)) (ρ 0) (ρ 1) r := by
  refine ⟨by simp, ?_, ?_, fun k hk hl => ?_⟩
  · rw [drop5_apply, hρ]
    simp [Chart.x, Chart.raw, add_comm]
  · rw [drop5_apply, hρ]
    simp [Chart.x, Chart.raw, sub_eq_add_neg, add_comm]
  · obtain ⟨j, rfl⟩ := ρ.surjective k
    rw [drop5_apply, hρ]
    fin_cases j <;> simp [Chart.x, Chart.raw] at hk hl ⊢

private theorem test_t {ρ : Equiv.Perm (Fin 4)}
    (hρ : ∀ j : Fin 4, (o.C.π 4).succAbove (ρ j) = o.C.π j.castSucc) (r : ℝ) :
    Spike (drop5 (o.C.π 4) (o.C.x 0 r 0 1 0)) (ρ 2) (ρ 3) (-r) := by
  refine ⟨by simp, ?_, ?_, fun k hk hl => ?_⟩
  · rw [drop5_apply, hρ]
    simp [Chart.x, Chart.raw, add_comm]
  · rw [drop5_apply, hρ]
    simp [Chart.x, Chart.raw, sub_eq_add_neg, add_comm]
  · obtain ⟨j, rfl⟩ := ρ.surjective k
    rw [drop5_apply, hρ]
    fin_cases j <;> simp [Chart.x, Chart.raw] at hk hl ⊢

private theorem affine_slope {s t a b : ℝ} {L : Form X}
    (h : ∀ᶠ r : ℝ in 𝓝 0, a + b*r = L (o.C.x 0 r s t 0)) : L o.C.D = b := by
  have h₀ : a = L (o.C.x 0 0 s t 0) := by simpa using h.self_of_nhds
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r, hr, he⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  rw [o.step s t r, map_add, ← h₀, map_smul, smul_eq_mul] at he
  apply mul_right_cancel₀ hr.ne'
  linarith only [he]

private theorem small_test : ∀ᶠ r : ℝ in 𝓝 0, |r| < 1/8 ∧ |4*r| < 1/2 := by
  filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num),
    eventually_gt_nhds (show (-1/8:ℝ) < 0 by norm_num)] with r hu hl
  rw [abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

/-- The two strict coordinate directions force incompatible slopes
of the same linear form, independently of the pair partition. -/
theorem not_neg (o : OneHorizontal m) (hs : m.v.s = -1) : False := by
  obtain ⟨π, L, hl⟩ := o.upper_end hs
  obtain ⟨ρ, hρ⟩ := o.axis_permutation
  have hi : |o.C.α*1 + o.C.β*0| < max |(1:ℝ)| |(0:ℝ)| := by
    simpa [abs_of_nonneg o.C.alpha_nonneg] using o.reg
  have hj : |o.C.α*0 + o.C.β*1| < max |(0:ℝ)| |(1:ℝ)| := by
    simpa [abs_of_nonneg o.C.beta_nonneg] using (show o.C.β < 1 by linarith only [o.C.beta_le_half])
  have ha : L o.C.D = (score π (ρ 0) + score π (ρ 1)) * 2 := by
    apply o.affine_slope (a := score π (ρ 1) - score π (ρ 0)) (s := 1) (t := 0)
    filter_upwards [hl 1 0 hi, small_test] with r hr h
    dsimp only at hr
    rw [neg_mul, (o.test_s hρ r).diff π h.1 h.2] at hr
    rw [← hr]
    ring
  have hb : L o.C.D = (score π (ρ 2) + score π (ρ 3)) * 6 := by
    apply o.affine_slope (a := score π (ρ 3) - score π (ρ 2)) (s := 0) (t := 1)
    filter_upwards [hl 0 1 hj, small_test] with r hr h
    dsimp only at hr
    rw [neg_mul, (o.test_t hρ r).diff π (by rw [abs_neg]; exact h.1) h.2] at hr
    rw [← hr]
    ring
  exact scores_ne π ρ (ha.symm.trans hb)

end MaxFive.OneHorizontal
end
end

/- HorizonPosKink -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.HorizonPos
open Four (kink kink_exchange)

section Algebra
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {f D : V → ℝ} {z w v : V}

private theorem value_of_ray (hj : Jet f w D) (hw : f w = 0) (a : ℝ)
    (hr : ∀ᶠ t : ℝ in 𝓝[>] 0, f (w + t • v) = t*a) : D v = a := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hp.and ((hj v).and hr)).exists
  rw [h₂,hw,zero_add] at h₁
  exact (mul_left_cancel₀ ht.ne' h₁).symm

private theorem abs_jet (hf : Shallow (fun x => |f x|)) (hj : Jet f w D)
    (hw : f w = 0) : Shallow (fun x => |D x|) :=
  hf.of_jet (hj.abs_of_zero hw)

/-- A jet and its absolute value have linear odd differences. A single transverse
unit crossing then fixes the jet in every plane spanned by a zero ray and the
crossing direction. -/
theorem transverse (hD : Shallow D) (hA : Shallow (fun x => |D x|))
    (hz : D z = 0) (hv : D v = 1) (hn : D (-v) = -1)
    (c t : ℝ) (ht : t ≠ 0) : D (c • z + t • v) = t := by
  obtain ⟨L,hL⟩ := hD.odd
  obtain ⟨M,hM⟩ := hA.odd
  have lv : L v = 2 := by rw [← hL, hv, hn]; norm_num
  have mv : M v = 0 := by rw [← hM, hv, hn]; norm_num
  have mker (x : V) (hx : L x = 0) : M x = 0 := by
    have e := sub_eq_zero.mp ((hL x).trans hx)
    rw [← hM, e, sub_self]
  have mz : M z = 0 := by
    have h := mker ((2 : ℝ) • z - L z • v) (by
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,lv]
      ring)
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mv] at h
    linarith only [h]
  have nz : D (-z) = 0 := by
    have h := hM z
    rw [hz,abs_zero,mz,zero_sub,neg_eq_zero,abs_eq_zero] at h
    exact h
  have lz : L z = 0 := by rw [← hL, hz,nz,sub_self]
  let y := c • z + t • v
  have ly := hL y
  have my := hM y
  have hyL : L y = 2 * t := by
    unfold y
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,lz,lv]
    ring
  have hyM : M y = 0 := by simp [y,mz,mv]
  rw [hyL] at ly
  rw [hyM,sub_eq_zero] at my
  rcases abs_eq_abs.mp my with he | he
  · exact (ht (by linarith only [ly,he])).elim
  · change D y = t
    linarith only [ly,he]

end Algebra

section Transport
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {f : V → ℝ} {z w v : V}

omit [FiniteDimensional ℝ V] in
theorem ray (x u : V) : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := u)))

private theorem generate_kinks (hf : Shallow f) (ha : Shallow (fun x => |f x|))
    (hw : f w = 0)
    (hz : ∀ᶠ c : ℝ in 𝓝[>] 0, f (w + c • z) = 0)
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, f (w + t • v) = t ∧ f (w + t • -v) = -t) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink f (w + c • z) v t = 0 ∧ kink (fun x => |f x|) (w + c • z) v t = 2*t := by
  obtain ⟨D,hj,hD⟩ := hf.jet w
  have hz' : D z = 0 := value_of_ray hj hw 0 (by simpa using hz)
  have hv' : D v = 1 := value_of_ray hj hw 1 (by simpa using hv.mono fun _ ht => ht.1)
  have hn' : D (-v) = -1 :=
    value_of_ray hj hw (-1) (by simpa using hv.mono fun _ ht => ht.2)
  have tr := transverse hD (abs_jet ha hj hw) hz' hv' hn'
  have hloc := hf.jet_local_zero hj
  have ht : Tendsto (fun c : ℝ => c • z) (𝓝[>] 0) (𝓝 (0 : V)) := by
    simpa using ray 0 z
  filter_upwards [hz,ht.eventually hloc.eventually_nhds] with c hc hu
  filter_upwards [eventually_mem_nhdsWithin,(ray (c • z) v).eventually hu,
      (ray (c • z) (-v)).eventually hu] with t h₀ hp hn
  have ht₀ : 0 < t := h₀
  rw [← add_assoc, hw, zero_add, tr c t ht₀.ne'] at hp
  rw [smul_neg, ← neg_smul, ← add_assoc, hw, zero_add, tr c (-t) (neg_ne_zero.mpr ht₀.ne')] at hn
  simp only [kink,hp,hn,hc,abs_of_pos ht₀,abs_neg,abs_zero]
  constructor <;> ring

private theorem zero_of_kinks (hf : Shallow f)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink f z v t = 0 ∧ kink (fun x => |f x|) z v t = 2*t) :
    f z = 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  by_contra hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have he := hf.cont.continuousAt.eventually (eventually_lt_nhds hneg)
    obtain ⟨t,ht,⟨h₁,h₂⟩,hu,hv⟩ :=
      (hp.and (h.and (((ray z v).eventually he).and ((ray z (-v)).eventually he)))).exists
    rw [smul_neg,← neg_smul] at hv
    simp only [kink] at h₁ h₂
    rw [abs_of_neg hu,abs_of_neg hv,abs_of_neg hneg] at h₂
    linarith only [ht,h₁,h₂]
  · have he := hf.cont.continuousAt.eventually (eventually_gt_nhds hpos)
    obtain ⟨t,ht,⟨h₁,h₂⟩,hu,hv⟩ :=
      (hp.and (h.and (((ray z v).eventually he).and ((ray z (-v)).eventually he)))).exists
    rw [smul_neg,← neg_smul] at hv
    simp only [kink] at h₁ h₂
    rw [abs_of_pos hu,abs_of_pos hv,abs_of_pos hpos] at h₂
    linarith only [ht,h₁,h₂]

/-- Transfer a crossing to another point of the same plane. Both second
differences are transported, so neither the sign nor the size can disappear. -/
theorem transfer (hf : Shallow f) (ha : Shallow (fun x => |f x|))
    (hw : f w = 0)
    (hz : ∀ᶠ c : ℝ in 𝓝[>] 0, f (w + c • z) = 0)
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, f (w + t • v) = t ∧ f (w + t • -v) = -t) :
    f z = 0 ∧ ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (z + c • w + t • v) + f (z + c • w + t • -v) = 0 ∧
      |f (z + c • w + t • v)| + |f (z + c • w + t • -v)| = 2*t := by
  have kt : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink f (z + c • w) v t = 0 ∧ kink (fun x => |f x|) (z + c • w) v t = 2*t := by
    filter_upwards [generate_kinks hf ha hw hz hv,
      kink_exchange hf z w v,kink_exchange ha z w v] with c h₁ h₂ h₃
    filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
    exact ⟨h₂.trans h₁.1,h₃.trans h₁.2⟩
  have zc : ∀ᶠ c : ℝ in 𝓝[>] 0, f (z + c • w) = 0 :=
    kt.mono fun _ hc => zero_of_kinks hf hc
  refine ⟨?_,?_⟩
  · obtain ⟨D,hj,_⟩ := hf.jet z
    exact tendsto_nhds_unique (hj.tendsto w) (tendsto_const_nhds.congr' (zc.mono fun _ he => he.symm))
  filter_upwards [kt,zc] with c h₁ h₂
  filter_upwards [h₁] with t ht
  simpa only [kink,smul_neg,neg_smul,h₂,abs_zero,mul_zero,sub_zero] using ht

end Transport
end MaxFive.HorizonPos
end
end

/- HorizonPosSign -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.HorizonPos
open Horizontal (Plane axis origin across)

def Inside (α β : ℝ) (u : Plane) : Prop :=
  |α * u 1 + β * u 2| < max |u 1| |u 2|

private theorem inside_near {α β : ℝ} (hd : |α-β| < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u in 𝓝 (c • axis), Inside α β u := by
  have hu : Continuous (fun u : Plane => |α * u 1 + β * u 2|) :=
    ((continuous_const.mul (continuous_apply 1)).add (continuous_const.mul (continuous_apply 2))).abs
  have hv : Continuous (fun u : Plane => max |u 1| |u 2|) :=
    (continuous_apply 1).abs.max (continuous_apply 2).abs
  apply hu.continuousAt.eventually_lt hv.continuousAt
  change |α * (c • axis) 1 + β * (c • axis) 2| < max |(c • axis) 1| |(c • axis) 2|
  have he : α * (c • axis) 1 + β * (c • axis) 2 = (α-β)*c := by
    simp [axis]
    ring
  rw [he,abs_mul,abs_of_pos hc]
  simpa [axis,abs_of_pos hc] using mul_lt_mul_of_pos_right hd hc

private theorem both_signs {a b t : ℝ} (ht : 0 < t)
    (h : a+b = 0) (h' : |a|+|b| = 2*t) :
    (0 < a ∧ b < 0) ∨ (0 < b ∧ a < 0) := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · exact Or.inr ⟨by linarith, hn⟩
  · rw [hz,show b = 0 by linarith only [h,hz],abs_zero] at h'
    linarith
  · exact Or.inl ⟨hp,by linarith⟩

/-- Opposite signs can be detected on two arbitrarily close rays of the strict
seam. The other seam need not be disjoint from the fifth coordinate. -/
theorem signs {α β : ℝ} (hd : |α-β| < 1)
    {f F : Plane → ℝ} (hf : Shallow f) (ha : Shallow (fun x => |f x|))
    (hw : f axis = 0) (hz : ∀ᶠ c : ℝ in 𝓝[>] 0, f (axis + c • origin) = 0)
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (axis + t • across) = t ∧ f (axis + t • -across) = -t)
    (hj : Jet f origin F) :
    f origin = 0 ∧
      (∃ u : Plane, u 0 = 0 ∧ Inside α β u ∧ 0 < F u) ∧
      (∃ u : Plane, u 0 = 0 ∧ Inside α β u ∧ F u < 0) := by
  obtain ⟨ho,hc⟩ := transfer hf ha hw hz hv
  refine ⟨ho, ?_⟩
  have hg : ∀ᶠ u in 𝓝 (0 : Plane), f (origin + u) = F u := by
    simpa only [ho,zero_add] using hf.jet_local_zero hj
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
  have ht : Tendsto (fun c : ℝ => c • axis) (𝓝[>] 0) (𝓝 (0 : Plane)) := by
    simpa using ray 0 axis
  obtain ⟨c,hc₀,hcx,hc₁⟩ := (hpos.and (hc.and (ht.eventually hg.eventually_nhds))).exists
  have hin := (inside_near hd hc₀).and hc₁
  obtain ⟨t,ht₀,⟨ht₁,ht₂⟩,⟨hp,he⟩,⟨hn,hf'⟩⟩ :=
    (hpos.and (hcx.and (((ray (c • axis) across).eventually hin).and
      ((ray (c • axis) (-across)).eventually hin)))).exists
  rw [← add_assoc] at he hf'
  rw [he,hf'] at ht₁ ht₂
  have h₁ : (c • axis + t • across) 0 = 0 := by simp [axis, across]
  have h₂ : (c • axis + t • -across) 0 = 0 := by simp [axis, across]
  rcases both_signs ht₀ ht₁ ht₂ with ⟨hpos',hneg⟩ | ⟨hpos',hneg⟩
  · exact ⟨⟨_,h₁,hp,hpos'⟩,⟨_,h₂,hn,hneg⟩⟩
  · exact ⟨⟨_,h₂,hn,hpos'⟩,⟨_,h₁,hp,hneg⟩⟩

end MaxFive.HorizonPos
end
end

