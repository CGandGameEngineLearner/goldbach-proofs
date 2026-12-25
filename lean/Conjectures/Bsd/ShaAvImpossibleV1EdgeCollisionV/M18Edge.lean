import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M17Edge

/-!
ShaAV EdgeCollisionV port part 18/20 (10 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Response.Limit ===
/-!
## Tangent responses

Normalized by probe scale c (actual fresh increment t*c). A response
is not assumed linear. Key properties are order in increments, scalar
translation, exact response on probe gates, and submodularity of mixed
charges.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ} {T T' : F L}

lemma lim_scale (c : ℝ) : Tendsto (fun b => b.t*c) r.u (𝓝 0) := by simpa using r.lim.mul_const c

/-- Before imposing finite charge. -/
def response (c : ℝ) (T : F L) (x : Bin D → L) :=
  limUnder r.u (fun b => b.reply n l (b.t*c) T (x b))

lemma lim_anchor (hc : 0 < c) (z) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) (anchor z) (x b)) r.u (𝓝 (z * r.weight l x)) :=
  ((pulse_limit (α p l) (r.lim_scale c) tendsto_const_nhds).mul (r.lim_weight l hx)).congr
    fun b => (b.reply_anchor n l (mul_pos b.pos hc) ..).symm

lemma lim_response (hc : 0 < c) (ht : Capped T) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) T (x b)) r.u (𝓝 (r.response n l c T x)) := by
  obtain ⟨a,d,ha,hd⟩ := (show Capped T from ht)
  exact tendsto_nhds_limUnder (converges_between
    (r.lim_anchor n l hc a hx) (r.lim_anchor n l hc d hx) fun b =>
      ⟨b.reply_mono n l (mul_pos b.pos hc) (capped_anchor _) ht ha (hx b),
       b.reply_mono n l (mul_pos b.pos hc) ht (capped_anchor _) hd (hx b)⟩)

lemma lim_shift (hc : 0 < c) (ht : Capped T) {z : Bin D → ℝ} {v}
    (hz : Tendsto z r.u (𝓝 v)) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) (shift T (z b)) (x b)) r.u
      (𝓝 (r.response n l c T x + v * r.weight l x)) := by
  have h := (((r.lim_scale c).mul hz).const_mul (α p l)).rexp.mul
    (r.lim_response n l hc ht hx)
  rw [zero_mul, mul_zero, exp_zero, one_mul] at h
  exact (h.add ((pulse_limit (α p l) (r.lim_scale _) hz).mul (r.lim_weight l hx))).congr
    fun b => (b.reply_shift n l (mul_pos b.pos hc) ht _ _).symm

/-- Response on the tangent lattice. -/
def resp (c : ℝ) (T : F L) (x : r.Tan) := r.response n l c T x.val

lemma lim_resp (hc : 0 < c) (ht : Capped T) (x : r.Tan) :
    Tendsto (fun b => b.reply n l (b.t*c) T (x.val b)) r.u (𝓝 (r.resp n l c T x)) :=
  r.lim_response n l hc ht x.mem

@[simp] lemma resp_bot (c T) : r.resp n l c T ⊥ = 0 := by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b => (b.reply_left n l _ _).symm).limUnder_eq

@[simp] lemma resp_zero (c x) : r.resp n l c 0 x = 0 := by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b => (b.reply_zero n l _ _).symm).limUnder_eq

lemma resp_anchor (hc : 0 < c) (z x) : r.resp n l c (anchor z) x = z * r.ν l x :=
  (r.lim_anchor n l hc z x.mem).limUnder_eq

lemma resp_shift (hc : 0 < c) (ht : Capped T) (z x) :
    r.resp n l c (shift T z) x = r.resp n l c T x + z * r.ν l x :=
  (r.lim_shift n l hc ht tendsto_const_nhds x.mem).limUnder_eq

lemma resp_mono (hc : 0 < c) (ht : Capped T) (ht' : Capped T') (h : T ≤ T') (I : Seg r.Tan) :
    I.d (r.resp n l c T) ≤ I.d (r.resp n l c T') :=
  le_of_tendsto_of_tendsto'
    ((r.lim_resp n l hc ht _).sub (r.lim_resp n l hc ht _))
    ((r.lim_resp n l hc ht' _).sub (r.lim_resp n l hc ht' _))
    fun b => b.d_reply_mono n l (mul_pos b.pos hc) ht ht' h (r.raw I b)

lemma resp_dil (hc : 0 < c) {a : ℝ} (ha : 0 < a) (ht : Capped T) (x) :
    r.resp n l c (dil a T) x = a * r.resp n l (a*c) T x := by
  refine ultr_eq (r.lim_resp n l hc (ht.dil _) x)
    ((r.lim_resp n l (mul_pos ha hc) ht x).const_mul _) fun b => ?_
  rw [b.reply_dil n l (mul_pos b.pos hc) ha, mul_assoc, mul_comm c a]

lemma resp_gate (hc : 0 < c) (ht : Capped T) (s : Lives D.base T) {U} (hu : U ∈ D.base)
    {f g} (rf : D.Reads l T f) (rg : D.Reads l (indic U) g) :
    r.resp n l c T (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * f x) := by
  refine ultr_eq (r.lim_resp n l hc ht _) ((r.lim_ν l ⊤).mul
    ((D.law l).limit (u := r.u) (a := fun x => g x * f x)
      (f := fun b x => g x * pulse (α p l) (b.t*c) (f x))
      (fun x => (pulse_limit (v := f x) (α p l) (r.lim_scale c)
        tendsto_const_nhds).const_mul (g x))))
    fun b => ?_
  rw [r.val_gate n hu]
  exact b.reply_gate n l (mul_pos b.pos hc) ht s hu rf rg

lemma shock_sub (hc : 0 < c) {R : F L} {X : ι → F L} (hr : Capped R)
    (hx : ∀ i, Capped (X i)) :
    Submod (fun x => r.h x / c - θ p * r.resp n none c R x -
      ρ p * (𝔼 i, r.resp n (some i) c (X i) x)) := by
  have h (x) : Tendsto (fun b => b.shock n c R X (x.val b)) r.u
      (𝓝 (r.h x / c - θ p * r.resp n none c R x -
        ρ p * (𝔼 i, r.resp n (some i) c (X i) x))) := by
    simp_rw [Bin.shock_eq _ n hc]
    exact (((r.lim_h x).div_const _).sub ((r.lim_resp n _ hc hr x).const_mul _)).sub
      ((tendsto_avg (fun i => r.lim_resp n _ hc (hx i) x)).const_mul _)
  intro x y
  exact le_of_tendsto_of_tendsto' ((h _).add (h _)) ((h _).add (h _))
    fun b => b.shock_sub n hc R X (x.val b) (y.val b)

/-- Reading the leg's own probe. -/
def P (c : ℝ) := r.resp n l c (D.probe l)

@[simp] lemma P_bot (c) : r.P n l c ⊥ = 0 := r.resp_bot ..

lemma P_gate (hc : 0 < c) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.P n l c (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * D.X x) :=
  r.resp_gate n l hc (D.probe_cap l) (D.probe_lives l) hu (D.reads_X l) rg

lemma P_top (hc : 0 < c) : r.P n l c ⊤ = 0 := by
  simpa [D.X_mean] using r.P_gate n l hc D.base.top_mem (D.reads_top l)

/-- One endpoint in isolation. -/
lemma one_sub [Nonempty ι] (i : ι) :
    Submod (fun x => (N ι / ρ p) * r.h x - r.P n (some i) 1 x) := by
  classical
  let X j := if j = i then D.probe (some i) else 0
  have hx (j) : Capped (X j) := by
    unfold X
    split
    · exact D.probe_cap _
    · exact capped_zero
  have e (x) : N ι * (𝔼 j, r.resp n (some j) 1 (X j) x) = r.P n (some i) 1 x := by
    rw [N_mul_avg, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [X, P]
    · intro j _ h
      simp [X, h]
  intro x y
  have h := r.shock_sub n one_pos capped_zero hx x y
  simp only [div_one, resp_zero, mul_zero, sub_zero] at h
  simp only [← e]
  have t := ρ_pos p
  have := N_pos ι
  field_simp
  linear_combination h

lemma P_inc (hc : 0 < c) (I : Seg r.Tan) :
    |I.d (r.P n l c)| ≤ M p * I.d (r.ν l) := by
  have e (z) : I.d (r.resp n l c (anchor z)) = z * I.d (r.ν l) := by
    simp [Seg.d, r.resp_anchor n l hc, mul_sub]
  rw [abs_le, ← neg_mul, ← e, ← e]
  have m := D.probe_bound l
  exact ⟨r.resp_mono n l hc (capped_anchor _) m.capped m.1 I,
    r.resp_mono n l hc m.capped (capped_anchor _) m.2 I⟩

lemma P_lip (hc : 0 < c) (x y) :
    |r.P n l c x - r.P n l c y| ≤ M p * (r.ν l).d1 x y := by
  rw [Val.d1_eq, Val.gap_eq, Val.gap_eq, inf_comm y, mul_add]
  refine (abs_sub_le _ (r.P n l c (x ⊓ y)) _).trans ?_
  rw [abs_sub_comm _ (r.P n l c y)]
  exact add_le_add (r.P_inc n l hc (Seg.mk inf_le_left)) (r.P_inc n l hc (Seg.mk inf_le_right))

lemma P_bound (hc : 0 < c) (x) : |r.P n l c x| ≤ M p * r.ν l x := by
  have t := r.P_inc n l hc (Seg.mk (show ⊥ ≤ x from bot_le))
  simpa [Seg.d, Seg.mk] using t

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Response.Limit ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Response.Radial ===
/-!
## Endpoint response decreases at dyadic scales

Concavity of pairing; inside the bin we subtract pairing against
the lower boundary, but this latter pairing is linear as we can
work in a joint flat there. The scalar exponential transform costs a
small shift in the midpoint inequality, disappearing on taking the
tangent.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology

/-- Ultrafilter uniformization from the convergent-parameter criterion. -/
lemma ultra_uniform {B X : Type*} [TopologicalSpace X] {u : Ultrafilter B}
    {s : Set X} (hs : IsCompact s) {P : B → X → Prop}
    (h : ∀ x ∈ s, ∀ f : B → X, (∀ b, f b ∈ s) → Tendsto f u (𝓝 x) →
      ∀ᶠ b in (u : Filter B), P b (f b)) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ s, P b x := by
  rcases s.eq_empty_or_nonempty with h'|⟨x₀,h₀⟩
  · simp [h']
  have pick (b) : ∃ x ∈ s, P b x → ∀ y ∈ s, P b y := by
    by_cases g : ∀ y ∈ s, P b y
    · exact ⟨_, h₀, fun _ => g⟩
    · push Not at g
      obtain ⟨y,hy,hn⟩ := g
      exact ⟨y,hy, fun h => False.elim (hn h)⟩
  choose f hf e using pick
  obtain ⟨x,hx,ht⟩ := hs.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ b in (u : Filter B), f b ∈ s from .of_forall hf))
  exact (h x hx f hf ht).mono e

private def Mid (a s ε x : ℝ) :=
  1 + exp (a * ((s*2)*x)) ≤ 2 * exp (a * (s*x + s*ε))

private lemma mid_event {B : Type*} {u : Ultrafilter B} {s : B → ℝ}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (M : ℝ) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ Set.Icc (-M) M, Mid a (s b) ε x := by
  refine ultra_uniform isCompact_Icc fun v _ f _ hf => ?_
  filter_upwards [Tendsto.eventually_lt
    (pulse_limit a hs (hf.const_mul 2))
    ((pulse_limit a hs (hf.add_const ε)).const_mul 2) (by linarith)] with b hb
  have g := mul_le_mul_of_nonneg_left hb.le (mul_pos ha (hp b)).le
  rw [pulse_eq, mul_left_comm (a * s b), pulse_eq, ← mul_assoc (s b), mul_add (s b)] at g
  unfold Mid
  linarith

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

omit [Fintype ι] in
private lemma mid_pair {x y z : F L} {S} (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (I : Seg L) (hi : indic I.fst ∈ S) (h : cadd x y ≤ dil 2 z) :
    (pair (indic I.snd) x - pair (indic I.fst) x) +
      (pair (indic I.snd) y - pair (indic I.fst) y) ≤
      2 * (pair (indic I.snd) z - pair (indic I.fst) z) := by
  have g := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd) h
  change pair (indic I.snd) _ - pair (indic I.fst) _ ≤
    pair (indic I.snd) _ - pair (indic I.fst) _ at g
  rw [pair_dil_right (by norm_num), pair_dil_right (by norm_num),
    pair_comm, pair_comm _ (cadd x y), hs.flat.linear hx hy hi] at g
  rw [pair_comm _ x, pair_comm _ x, pair_comm _ y, pair_comm _ y]
  linear_combination g + pair_cadd x y (indic I.snd)

omit [Fintype ι] in
private lemma mid_pot {a s ε M : ℝ} (ha : 0 < a) (hp : 0 < s)
    (h : ∀ v ∈ Set.Icc (-M) M, Mid a s ε v)
    {S} (hs : MaxFlat S) {x y : F L} (hx : x ∈ S) (hy : y ∈ S)
    (cx : Capped x) (cy : InCap (-M) M y) (I : Seg L) (hi : indic I.fst ∈ S) :
    I.d (pot a x) + I.d (pot a (cadd x (dil (s*2) y))) ≤
      2 * I.d (pot a (cadd x (dil s (shift y ε)))) := by
  obtain ⟨μ,m⟩ := hs.scores
  have y₁ := hs.flat.dil_mem hy (s*2)
  have y₂ := hs.flat.dil_mem (hs.shift_mem hy ε) s
  have x₁ := hs.flat.cadd_mem hx y₁
  have x₂ := hs.flat.cadd_mem hx y₂
  have c₁ := cx.cadd (cy.capped.dil (s*2))
  have c₂ := cx.cadd ((cy.capped.shift ε).dil s)
  have f := heat_mem a hs hx cx
  have g := heat_mem a hs x₁ c₁
  have k := heat_mem a hs x₂ c₂
  refine mid_pair hs f g I hi (m.le_of_ae hs (hs.flat.cadd_mem f g) (hs.flat.dil_mem k _) ?_)
  filter_upwards [m.ae_cadd f g, m.ae_dil k (by norm_num : (0:ℝ) ≤ 2),
    ae_heat a hs m hx cx, ae_heat a hs m x₁ c₁, ae_heat a hs m x₂ c₂,
    m.ae_cadd hx y₁, m.ae_cadd hx y₂, m.ae_dil hy (show 0 ≤ s*2 by positivity),
    m.ae_dil (hs.shift_mem hy ε) hp.le, m.ae_shift hy ε, m.ae_cap hs hy cy]
    with ω e d u v w b c l r t m
  rw [e,d,u,v,w,b,c,l,r,t, mul_add a, exp_add, mul_add a, exp_add, mul_add s]
  have hm := h _ m
  unfold Mid at hm
  linear_combination (exp (a * ω x) / a) * hm

private lemma Bin.mid_reply (b : Bin D) (n) (i : ι) {s ε : ℝ} (hp : 0 < s)
    (h : ∀ v ∈ Set.Icc (-M p) (M p), Mid (α p (some i)) s ε v)
    {x} (hx : x ∈ b.I) :
    b.reply n (some i) (s*2) (D.probe (some i)) x ≤
      b.reply n (some i) s (shift (D.probe (some i)) ε) x := by
  have hy := D.send_on (b.j n) (D.probe_lives (some i))
  obtain ⟨_,hs,mx,my,mi,-⟩ := D.S.flat_rect (b.disjoint n) (b.supp n (some i)) hy
    (D.S.on_indic.mpr (b.left n)) hy
  have d (s T) : b.reply n (some i) s T x =
      (b.I.left hx).d (b.reply n (some i) s T) := by simp [Seg.d]
  rw [d, d s, d_reply, d_reply, after, after, D.send_shift]
  have e := mid_pot (α_pos p i) hp h hs mx my (b.X.cap _)
    (D.send_bound _ (D.probe_bound _)) (b.I.left hx) mi
  linear_combination (1 / (s*2)) * e

lemma Frame.P_double (r : Frame D) (n) (i : ι) {c : ℝ} (hc : 0 < c) (x) :
    r.P n (some i) (2*c) x ≤ r.P n (some i) c x := by
  have h (ε : ℝ) (he : 0 < ε) :
      r.P n (some i) (2*c) x ≤ r.P n (some i) c x + ε * r.ν (some i) x := by
    rw [P, P, ← r.resp_shift n _ hc (D.probe_cap _)]
    refine le_of_tendsto_of_tendsto (r.lim_resp n _ (by positivity) (D.probe_cap _) x)
      (r.lim_resp n _ hc ((D.probe_cap _).shift _) x) ?_
    filter_upwards [mid_event (r.lim_scale c) (fun b => mul_pos b.pos hc)
      (α_pos p i) he (M p)] with b hb
    rw [mul_comm 2, ← mul_assoc]
    exact b.mid_reply n i (mul_pos b.pos hc) hb (x.mem b)
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
    ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (r.ν (some i) x)
      |>.const_add (r.P n (some i) c x))
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Response.Radial ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Response.Tail ===
/-!
## Tangent exercise inequalities

For a strike z also read response to the positive excess. This
majorizes (in increments) both zero and the response to the signed
excess. It pays exactly on the strike gate.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ}

/-- Response to the positive excess. -/
def tail (c z : ℝ) := r.resp n l c (shift (D.probe l) (-z) ⊔ 0)

/-- Total at any scale. -/
def premium (z : ℝ) := r.ν l ⊤ * D.law l (fun x => max (D.X x - z) 0)

/-- Probe strike cut lifted to the tangent. -/
def strike (z : ℝ) := r.gate n (cut (D.probe l) z)

@[simp] lemma h_strike (z) : r.h (r.strike n l z) = 0 := r.h_gate ..

@[simp] lemma tail_bot (c z) : r.tail n l c z ⊥ = 0 := r.resp_bot ..

lemma tail_mono (hc : 0 < c) (z) : Monotone (r.tail n l c z) := by
  intro x y h
  have t := r.resp_mono n l hc capped_zero (((D.probe_cap l).shift (-z)).sup capped_zero)
    le_sup_right (Seg.mk h)
  simpa [Seg.d] using! t

lemma tail_anti (hc : 0 < c) {s t : ℝ} (h : s ≤ t) (I : Seg r.Tan) :
    I.d (r.tail n l c t) ≤ I.d (r.tail n l c s) :=
  r.resp_mono n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_cap l).shift _).sup capped_zero)
    (sup_le_sup (monotone_shift _ (neg_le_neg h)) le_rfl) I

lemma tail_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.P n l c) - z * I.d (r.ν l) ≤ I.d (r.tail n l c z) := by
  have cp := (D.probe_cap l).shift (-z)
  refine le_trans ?_ (r.resp_mono n l hc cp (cp.sup capped_zero) le_sup_left I)
  simp only [Seg.d, P, r.resp_shift n l hc (D.probe_cap l)]
  exact le_of_eq (by ring)

lemma tail_double (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.tail n l c z) ≤ 2 * I.d (r.tail n l (2*c) z) := by
  have cp := ((D.probe_cap l).shift (-z)).sup capped_zero
  have h {y : F L} (hy : 0 ≤ y) : y ≤ dil 2 y := by
    rw [← cadd_self]
    simpa using! cadd_mono (le_refl y) hy

  refine (r.resp_mono n l hc cp (cp.dil _) (h le_sup_right) I).trans_eq ?_
  simp only [Seg.d, r.resp_dil n l hc (show (0:ℝ) < 2 by norm_num) cp, tail, mul_sub]

lemma tail_gate (hc : 0 < c) (z) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.tail n l c z (r.gate n U) =
      r.ν l ⊤ * D.law l (fun x => g x * max (D.X x - z) 0) := by
  have rz := D.reads_anchor l 0
  rw [anchor_zero] at rz
  simp only [sub_eq_add_neg]
  exact r.resp_gate n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_lives l).shift _).sup (lives_zero _))
    hu (((D.reads_X l).shift _).sup rz) rg

lemma tail_top (hc : 0 < c) (z) : r.tail n l c z ⊤ = r.premium l z := by
  simpa using! r.tail_gate n l hc z D.base.top_mem (D.reads_top l)

lemma tail_le (hc : 0 < c) (z x) :
    r.tail n l c z x ≤ r.premium l z :=
  (r.tail_mono n l hc z le_top).trans_eq (r.tail_top n l hc z)

lemma signed_le (hc : 0 < c) (z x) :
    r.P n l c x - z * r.ν l x ≤ r.tail n l c z x := by
  have t := r.tail_dominates n l hc z (Seg.mk (show ⊥ ≤ x from bot_le))
  simpa [Seg.d, Seg.mk] using t

lemma exercise (hc : 0 < c) (z) :
    r.P n l c (r.strike n l z) - z * r.ν l (r.strike n l z) = r.premium l z := by
  have t := (D.reads_X l).ind_cut z
  have s := D.probe_lives l z
  have e := t.law.trans (len_ind _)
  rw [strike, r.P_gate n l hc s t, r.ν_gate n l s, ← e, mul_left_comm z,
    ← mul_sub, ← Read.mul, ← Read.sub, premium]
  congr 1
  refine Read.congr _ fun x => ?_
  split
  · rename_i h
    rw [one_mul, mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rename_i h
    rw [zero_mul, mul_zero, sub_zero, max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]

lemma signed_eq (hc : 0 < c) (z) {x} (hx : x ≤ r.strike n l z) :
    r.P n l c x - z * r.ν l x = r.tail n l c z x := by
  refine le_antisymm (r.signed_le n l hc z x) ?_
  have t := r.tail_dominates n l hc z (Seg.mk hx)
  simp only [Seg.d, Seg.mk] at t
  linarith [r.tail_le n l hc z (r.strike n l z), r.exercise n l hc z]

lemma double_on (hc : 0 < c) (z) (I : Seg r.Tan) (h : I.snd ≤ r.strike n l z) :
    I.d (r.P n l c) + z * I.d (r.ν l) ≤ 2 * I.d (r.P n l (2*c)) := by
  have t := (r.tail_dominates n l hc z I).trans (r.tail_double n l hc z I)
  simp only [Seg.d] at t ⊢
  have hp : 0 < 2*c := by positivity
  rw [← r.signed_eq n l hp z h, ← r.signed_eq n l hp z (I.fst_le_snd.trans h)] at t
  linarith

lemma premium_continuous : Continuous (r.premium l) :=
  continuous_const.mul ((D.law l).continuous fun _ => (continuous_const.sub continuous_id).max
    continuous_const)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Response.Tail ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Basic ===
/-!
## Tangent regret

This is the first-order excess of a thermal test at scaled threshold z
over the classical switch risk. We allow a root multiplier a (one in
the asymptotic argument; also two, for comparing adjacent scales).
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

namespace Input
variable (D)

/-- Classical switch score; at a=1 the same chord as `mix`. -/
def switch (a : ℝ) (w : D.Ω) := ρ p * D.X w + a * θ p * D.R w

lemma switch_bound (w) : D.switch 1 w ∈ Set.Icc (-M p) (M p) := by
  rw [switch, one_mul]
  have := ρ_pos p
  have := θ_pos p
  constructor
  · linear_combination ρ p * (D.X_bound w).1 + θ p * (D.R_bound w).1 +
      M p * ρ_add_θ p
  · linear_combination ρ p * (D.X_bound w).2 + θ p * (D.R_bound w).2 +
      M p * ρ_add_θ p

end Input

namespace Frame
variable (r : Frame D)

/-- In-limit joint law on endpoint/root slots. -/
def E := Read.mixture (fun i => D.law (some i)) (fun i => r.ν_nn (some i) ⊤)

lemma E_run (f) : r.E f = 𝔼 i, r.ν (some i) ⊤ * D.law (some i) f :=
  Read.mixture_run ..

lemma E_const (c) : r.E (fun _ => c) = c := by
  simp only [E_run, D.law_const, ← Finset.expect_mul, ν_avg, ν_total, one_mul]

lemma E_X : r.E D.X = 0 := by simp [E_run, D.X_mean]
lemma E_R : r.E D.R = 0 := by simp [E_run, D.R_mean]

lemma E_switch (a) : r.E (D.switch a) = 0 := by
  unfold Input.switch
  rw [Read.add, Read.mul, Read.mul, E_X, E_R]
  ring

/-- Mean classical call. -/
def call (a z : ℝ) := r.E fun w => max (D.switch a w - z) 0

lemma call_nn (a z) : 0 ≤ r.call a z := r.E.nn fun _ => le_max_right ..

lemma call_cont (a) : Continuous (r.call a) :=
  r.E.continuous fun _ => (continuous_const.sub continuous_id).max continuous_const

lemma call_lip (a z t) : r.call a z ≤ r.call a t + |z - t| := by
  rw [call, call, ← r.E_const |z - t|, ← Read.add]
  refine r.E.mono fun w => max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
  linear_combination le_max_left (D.switch a w - t) 0 + neg_le_abs (z - t)

variable (n : ℕ) {c a : ℝ}

def voices (c : ℝ) (x : r.Tan) := 𝔼 i, r.P n (some i) c x

lemma voices_double (hc : 0 < c) (x) : r.voices n (2*c) x ≤ r.voices n c x :=
  avg_le fun i => r.P_double n i hc x

@[simp] lemma voices_bot (c) : r.voices n c ⊥ = 0 := by simp [voices]

/-- The submodular part. -/
def H (c a : ℝ) (x : r.Tan) :=
  r.h x / c - a * θ p * r.P n none (a*c) x - ρ p * r.voices n c x

/-- Tangent regret at scale c with multiplier a. -/
def Q (c a z : ℝ) (x : r.Tan) :=
  r.H n c a x + z * r.ν none x + r.call a z

lemma H_one (c x) :
    r.H n c 1 x =
      r.h x / c - θ p * r.P n none c x - ρ p * (𝔼 i, r.P n (some i) c x) := by
  rw [H, one_mul, one_mul, voices]

lemma H_sub (hc : 0 < c) (ha : 0 < a) : Submod (r.H n c a) := by
  have h := r.shock_sub n hc ((D.probe_cap none).dil a) (fun i => D.probe_cap (some i))
  simp only [r.resp_dil n none hc ha (D.probe_cap _), ← mul_assoc, mul_comm (θ p) a] at h
  exact h

lemma Q_sub (hc : 0 < c) (ha : 0 < a) (z) : Submod (r.Q n c a z) := by
  intro x y
  unfold Q
  linear_combination r.H_sub n hc ha x y + z * (r.ν none).add x y

lemma Q_bot (c a z) : r.Q n c a z ⊥ = r.call a z := by simp [Q, H]

lemma Q_top (hc : 0 < c) (ha : 0 < a) (z) :
    r.Q n c a z ⊤ = z + r.call a z := by
  simp [Q, H, P_top _ _ _ (mul_pos ha hc), voices, P_top _ _ _ hc]

lemma Q_high (c) {z} (hz : M p ≤ z) : r.Q n c 1 z ⊥ = 0 := by
  rw [Q_bot, call]
  exact (r.E.congr (g := fun _ => 0) fun w =>
    max_eq_right (sub_nonpos.mpr ((D.switch_bound w).2.trans hz))).trans r.E.zero

lemma Q_low (hc : 0 < c) {z} (hz : z ≤ -M p) : r.Q n c 1 z ⊤ = 0 := by
  have e : r.call 1 z = r.E (fun w => D.switch 1 w - z) :=
    r.E.congr fun w => max_eq_left (sub_nonneg.mpr (hz.trans (D.switch_bound w).1))
  rw [r.Q_top n hc one_pos, e, Read.sub, E_switch, E_const]
  ring

lemma Q_cont (c a x) : Continuous fun z => r.Q n c a z x :=
  (continuous_const.add (continuous_id.mul continuous_const)).add (r.call_cont _)

lemma ν_root_le (x) : r.ν none x ≤ 1 := ((r.ν none).mono le_top).trans_eq r.ν_total

lemma Q_lip (c a z t x) :
    r.Q n c a z x ≤ r.Q n c a t x + 2 * |z - t| := by
  unfold Q
  have h := mul_le_mul (le_abs_self (z - t)) (r.ν_root_le x) (r.ν_nn none x) (abs_nonneg _)
  linear_combination h + r.call_lip a z t

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Basic ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Signal ===
/-!
## Exact probe tracks and endpoint regrets
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

section
variable (l : Option ι)

lemma strike_low {z} (hz : z < -(2*M p)) : r.strike n l z = ⊤ := by
  rw [strike, (D.probe_bound l).cut_top (by linarith [M_pos p])]
  exact r.gate_top n

lemma strike_high {z} (hz : 2*M p < z) : r.strike n l z = ⊥ := by
  rw [strike, (D.probe_bound l).cut_bot (by linarith [M_pos p])]
  exact r.gate_bot n

end

variable (i : ι)

/-- Probe reading for i. -/
def signal : Track r.Tan where
  atZ := r.strike n (some i)
  anti _ _ h := r.gate_mono n (antitone_cut _ h)
  finite := ((D.step (some i)).image (r.gate n)).subset
    (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ => r.strike_low n _
  high := (eventually_gt_atTop _).mono fun _ => r.strike_high n _

lemma signal_box : Boxed p (r.signal n i) where
  lo := r.strike_low n _
  hi := r.strike_high n _

/-- Endpoint regret (including charge at the single-endpoint rate). -/
def miss (z : ℝ) (x : r.Tan) :=
  (N ι / ρ p) * r.h x - r.P n (some i) 1 x + z * r.ν (some i) x + r.premium (some i) z

lemma miss_signal (z) : r.miss n i z (r.signal n i z) = 0 := by
  change r.miss n i z (r.strike ..) = 0
  rw [miss, h_strike]
  linear_combination -r.exercise n (some i) one_pos z

variable [Nonempty ι]

lemma miss_sorts : Sorts (r.ν (some i)) (r.miss n i) where
  nn z x := by
    have t := (r.signed_le n (some i) one_pos z x).trans (r.tail_le n _ one_pos z x)
    have h := mul_nonneg (div_pos (N_pos ι) (ρ_pos p)).le (r.h_nn x)
    unfold miss
    linarith
  cont x := (continuous_const.add (continuous_id.mul continuous_const)).add
    (r.premium_continuous _)
  sub z x y := by
    unfold miss
    linear_combination r.one_sub n i x y + z * (r.ν (some i)).add x y
  slope := by intros; unfold miss; ring
  low := (r.signal n i).low.mono fun z h => h ▸ r.miss_signal n i z
  high := (r.signal n i).high.mono fun z h => h ▸ r.miss_signal n i z

/-- Average miss. -/
def penalty (z : ℝ) (x : r.Tan) := 𝔼 j, r.miss n j z x

lemma error_signal (X) {t} (ht : 0 < t) :
    error (r.ν (some i)) X (r.signal n i) ≤
      2*t * (r.ν (some i)) ⊤ + (2/t) * (∫ z, r.miss n i z (X z)) := by
  simpa [miss_signal] using (r.miss_sorts n i).bound X (r.signal n i) ht

omit [Nonempty ι] in
lemma penalty_out {X} (bx : Boxed p X) {z} (hz : z ∉ strip p) :
    r.penalty n z (X z) = 0 := by
  have h (j) : r.miss n j z (X z) = 0 := by
    rw [bx.agree (r.signal_box n j) hz, miss_signal]
  simp [penalty, h]

lemma penalty_eq (z x) :
    r.penalty n z x = (N ι / ρ p) * r.h x - r.voices n 1 x +
      z * r.ν none x + (𝔼 i, r.premium (some i) z) := by
  simp [penalty, miss, voices, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, ν_avg]

lemma int_penalty (X : Track r.Tan) : Integrable fun z => r.penalty n z (X z) := by
  simp only [penalty, Finset.expect, NNRat.smul_def]
  exact (integrable_finsetSum _ fun i _ => (r.miss_sorts n i).integrable X).const_mul _

lemma error_mean (X) {t} (ht : 0 < t) :
    (𝔼 i, error (r.ν (some i)) X (r.signal n i)) ≤
      2*t + (2/t) * (∫ z, r.penalty n z (X z)) := by
  apply (avg_le fun i => r.error_signal n i X ht).trans_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, ν_avg, ν_total, mul_one]
  simp only [penalty, Finset.expect, NNRat.smul_def]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (r.miss_sorts n i).integrable X)]

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Signal ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Slice ===
/-!
## Slicing along the fresh root
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

namespace Seg
variable {L : Type*} [Lattice L] (I : Seg L)

lemma d_mono {f : L → ℝ} (hf : Monotone f) {J : Seg L} (h : J ≤ I) :
    J.d f ≤ I.d f := sub_le_sub (hf h.2) (hf h.1)

/-- Slice the cut x by I, without projection to I. -/
def slice (x : L) := mk (inf_le_inf_left x I.fst_le_snd)

/-- Its projection. -/
def graded (x : L) := I.left (I.res_mem x)

lemma graded_le (x) : I.graded x ≤ I := I.left_le _

lemma graded_d (x) {f} (h : Submod f) :
    (I.graded x).d f ≤ (I.slice x).d f := by
  have g := h I.fst (x ⊓ I.snd)
  rw [inf_left_comm, inf_eq_left.mpr I.fst_le_snd] at g
  change f (I.fst ⊔ _) - f I.fst ≤ f (x ⊓ I.snd) - f (x ⊓ I.fst)
  linarith

end Seg

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ)

def wall (j : D.Edge) := r.gate n (D.wall j)

lemma wall_mono : Monotone (r.wall n) := (r.gate_mono n).comp D.wall_mono

@[simp] lemma wall_zero : r.wall n 0 = ⊥ := by simp [wall]
@[simp] lemma wall_last : r.wall n (Fin.last _) = ⊤ := by simp [wall]

@[simp] lemma h_wall (j) : r.h (r.wall n j) = 0 := r.h_gate ..

def pane (j : D.Slot) : Seg r.Tan := Seg.mk (r.wall_mono n (show j.castSucc < j.succ from Fin.castSucc_lt_succ).le)

lemma pane_snd (j : D.Slot) :
    (r.pane n j).snd = r.strike n none (D.score j) := by
  change r.gate n (D.wall j.succ) = _
  rw [D.wall_succ, strike]

lemma sum_slice (x) (f) :
    ∑ j, ((r.pane n j).slice x).d f = f x - f ⊥ := by
  simpa only [wall_zero, wall_last, inf_top_eq, inf_bot_eq] using! sum_rises (fun j => f (x ⊓ r.wall n j))

variable {c : ℝ}

/-- Average positive excess response. -/
def tails (c z : ℝ) (x : r.Tan) := 𝔼 i, r.tail n (some i) c z x

lemma d_tails (I : Seg r.Tan) (c z) :
    I.d (r.tails n c z) = 𝔼 i, I.d (r.tail n (some i) c z) := (Finset.expect_sub_distrib ..).symm

lemma d_voices (I : Seg r.Tan) (c) :
    I.d (r.voices n c) = 𝔼 i, I.d (r.P n (some i) c) := (Finset.expect_sub_distrib ..).symm

lemma tails_mono (hc : 0 < c) (z) : Monotone (r.tails n c z) :=
  fun _ _ h => avg_le fun _ => r.tail_mono n _ hc z h

lemma tails_anti (hc : 0 < c) {s t : ℝ} (h : s ≤ t) (I : Seg r.Tan) :
    I.d (r.tails n c t) ≤ I.d (r.tails n c s) := by
  rw [d_tails, d_tails]
  exact avg_le fun _ => r.tail_anti n _ hc h I

lemma tails_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.voices n c) - z * I.d (r.ν none) ≤ I.d (r.tails n c z) := by
  rw [d_tails, d_voices, ← d_avg, Finset.mul_expect, ← Finset.expect_sub_distrib]
  exact avg_le fun _ => r.tail_dominates n _ hc z I

/-- Cell tail. -/
def ribbon (j : D.Slot) (s : ℝ) :=
  r.E (fun w => if w.1 = j then max (D.X w - s) 0 else 0)

lemma ribbon_cont (j) : Continuous (r.ribbon j) := by
  refine r.E.continuous fun w => ?_
  split
  · exact (continuous_const.sub continuous_id).max continuous_const
  · exact continuous_const

lemma pane_tail (hc : 0 < c) (l) (j : D.Slot) (s) :
    (r.pane n j).d (r.tail n l c s) =
      r.ν l ⊤ * D.law l (fun w => if w.1 = j then max (D.X w - s) 0 else 0) := by
  change r.tail n l c s (r.gate n (D.wall j.succ)) -
    r.tail n l c s (r.gate n (D.wall j.castSucc)) = _
  rw [r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    ← mul_sub, ← Read.sub]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [← sub_mul, D.stripe_diff, ite_mul, one_mul, zero_mul]

lemma pane_tails (hc : 0 < c) (j : D.Slot) (s) :
    (r.pane n j).d (r.tails n c s) = r.ribbon j s := by
  rw [d_tails, ribbon, E_run]
  exact avg_congr fun _ => r.pane_tail n hc ..

lemma pane_root_tail (hc : 0 < c) (j : D.Slot) :
    (r.pane n j).d (r.tail n none c (D.score j)) = 0 := by
  rw [r.pane_tail n hc, ν_total, one_mul]
  refine (D.law_diag ?_).trans (D.law none).zero
  simp [Input.X]

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Slice ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Cell ===
/-!
## Cell decomposition and nonnegativity

A cell uses the increment along the sliced cut, not the graded cut.
The latter gives a lower bound by submodularity.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

namespace Input
variable (D)

def localZ (a z : ℝ) (j : D.Slot) := (z - a * θ p * D.score j) / ρ p

lemma localZ_eq (a z) (j) :
    ρ p * D.localZ a z j = z - a * θ p * D.score j :=
  mul_div_cancel₀ _ (ρ_pos p).ne'

lemma localZ_mono (z) : Monotone (D.localZ 1 z) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (D.score_anti.antitone h)
      (mul_pos one_pos (θ_pos p)).le) _) (ρ_pos p).le

lemma localZ_shift (z j) :
    D.localZ 2 (z + θ p * D.score j) j = D.localZ 1 z j := by
  unfold localZ
  ring

end Input

namespace Frame
variable (r : Frame D)

lemma sum_ribbon (a z) :
    ∑ j, ρ p * r.ribbon j (D.localZ a z j) = r.call a z := by
  unfold ribbon call
  rw [← Finset.mul_sum, ← Read.sum, ← Read.mul]
  refine r.E.congr fun w => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_max_of_nonneg _ _ (ρ_pos p).le,
    mul_sub, D.localZ_eq, mul_zero, Input.switch, Input.R]
  ring_nf

variable (n : ℕ)

/-- Cell regret for one root score slot. -/
def cell (c a : ℝ) (j : D.Slot) (z : ℝ) (x : r.Tan) :=
  ((r.pane n j).slice x).d (r.Q n c a z) + ρ p * r.ribbon j (D.localZ a z j)

lemma sum_cell (c a z x) : ∑ j, r.cell n c a j z x = r.Q n c a z x := by
  unfold cell
  rw [Finset.sum_add_distrib, sum_slice, Q_bot, sum_ribbon, sub_add_cancel]

lemma cell_cont (c a j x) : Continuous (fun z => r.cell n c a j z x) :=
  ((r.Q_cont n c a _).sub (r.Q_cont n c a _)).add
    (continuous_const.mul ((r.ribbon_cont j).comp
      ((continuous_id.sub continuous_const).div_const _)))

lemma d_Q (c a z) (I : Seg r.Tan) :
    I.d (r.Q n c a z) =
      I.d r.h / c - a * θ p * I.d (r.P n none (a*c)) -
      ρ p * I.d (r.voices n c) + z * I.d (r.ν none) := by
  unfold Seg.d Q H
  ring

variable {c a : ℝ}

lemma cell_nn (hc : 0 < c) (ha : 0 < a) (j z x) :
    0 ≤ r.cell n c a j z x := by
  let I := (r.pane n j).graded x
  unfold cell
  refine le_trans ?_ (add_le_add_left ((r.pane n j).graded_d x (r.Q_sub n hc ha z)) _)
  have cp := mul_pos ha hc
  have root : I.d (r.P n none (a*c)) - D.score j * I.d (r.ν none) ≤ 0 :=
    (r.tail_dominates n none cp (D.score j) I).trans
      (((r.pane n j).d_mono (r.tail_mono n none cp _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_root_tail n cp j))
  have ends : I.d (r.voices n c) - D.localZ a z j * I.d (r.ν none) ≤
      r.ribbon j (D.localZ a z j) :=
    (r.tails_dominates n hc _ I).trans
      (((r.pane n j).d_mono (r.tails_mono n hc _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_tails n hc j _))
  have nn : 0 ≤ I.d r.h / c :=
    div_nonneg (sub_nonneg.mpr ((r.h_wall n j.castSucc).trans_le (r.h_nn _))) hc.le
  rw [d_Q]
  change 0 ≤ I.d r.h / c - _ - _ + _ + _
  have := ρ_pos p
  have := θ_pos p
  linear_combination nn + (a * θ p) * root + ρ p * ends +
    I.d (r.ν none) * D.localZ_eq a z j

lemma Q_nn (hc : 0 < c) (ha : 0 < a) (z x) : 0 ≤ r.Q n c a z x :=
  (Finset.sum_nonneg (fun j _ => r.cell_nn n hc ha j z x)).trans_eq (r.sum_cell n c a z x)

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Cell ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Weave ===
/-!
## Abstract shear

Shift a track by amounts decreasing along a chain of walls. A submodular
functional on the resulting track is majorized by the sum of increments on
the cells.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open Filter

variable {L : Type*} [Lattice L] [BoundedOrder L] {k : ℕ}

structure Loom (L : Type*) [Lattice L] [BoundedOrder L] (k : ℕ) where
  wall : Fin (k+1) → L
  mono : Monotone wall
  zero : wall 0 = ⊥
  last : wall (Fin.last _) = ⊤
  shift : Fin k → ℝ
  anti : Antitone shift

namespace Loom
variable (w : Loom L k) (x : Fin k → L)

/-- Weave head. -/
def row : Fin (k+1) → L := Fin.induction ⊥ (fun j a => a ⊔ (x j ⊓ w.wall j.succ))

lemma row_zero : w.row x 0 = ⊥ := by simp [row]
lemma row_succ (j : Fin k) :
    w.row x j.succ = w.row x j.castSucc ⊔ (x j ⊓ w.wall j.succ) := by simp [row]

lemma row_le (j) : w.row x j ≤ w.wall j := by
  induction j using Fin.induction with
  | zero => rw [row_zero]; exact bot_le
  | succ j ih =>
    rw [row_succ]
    exact sup_le (ih.trans (w.mono Fin.castSucc_lt_succ.le)) inf_le_right

lemma row_ge (j) {a} (h : ∀ i, i.succ ≤ j → a ≤ x i) : a ⊓ w.wall j ≤ w.row x j := by
  cases j using Fin.cases with
  | zero => simp [row_zero, w.zero]
  | succ j =>
    rw [row_succ]
    exact le_sup_of_le_right (inf_le_inf_right _ (h j le_rfl))

def weave := w.row x (Fin.last _)

lemma weave_mono : Monotone w.weave := by
  intro x y h
  suffices ∀ j, w.row x j ≤ w.row y j from this _
  intro j
  induction j using Fin.induction with
  | zero => simp [row_zero]
  | succ j ih =>
    rw [row_succ, row_succ]
    exact sup_le_sup ih (inf_le_inf_right _ (h j))

lemma weave_const (a) : w.weave (fun _ => a) = a := by
  apply le_antisymm
  · suffices ∀ j, w.row (fun _ => a) j ≤ a from this _
    intro j
    induction j using Fin.induction with
    | zero => simp [row_zero]
    | succ j ih => rw [row_succ]; exact sup_le ih inf_le_left
  · simpa [weave, w.last] using w.row_ge (fun _ => a) (Fin.last _) (fun _ _ => le_refl a)

lemma inf_row (hx : Antitone x) (j : Fin k) :
    w.row x j.castSucc ⊓ (x j ⊓ w.wall j.succ) = x j ⊓ w.wall j.castSucc :=
  le_antisymm (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (w.row_le _ _)))
    (le_inf (w.row_ge x _ fun _ h => hx (le_of_lt h))
      (inf_le_inf_left _ (w.mono Fin.castSucc_lt_succ.le)))

lemma charge (hx : Antitone x) {f} (hf : Submod f) :
    f (w.weave x) - f ⊥ ≤
      ∑ j, (f (x j ⊓ w.wall j.succ) - f (x j ⊓ w.wall j.castSucc)) := by
  have tel := sum_rises (fun j => f (w.row x j))
  rw [row_zero] at tel
  rw [weave, ← tel]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [row_succ, ← w.inf_row x hx j]
  linear_combination hf (w.row x j.castSucc) (x j ⊓ w.wall j.succ)

variable (X : Track L)

def thread (z : ℝ) (j) := X (z + -w.shift j)

lemma thread_anti (z) : Antitone (w.thread X z) :=
  fun _ _ h => X.anti (add_le_add_right (neg_le_neg (w.anti h)) z)

def shear : Track L where
  atZ z := w.weave (w.thread X z)
  anti _ _ h := w.weave_mono (fun _ => X.anti (add_le_add_left h _))
  finite := ((Set.Finite.pi' fun _ => X.finite).image w.weave).subset (by
    rintro _ ⟨z,rfl⟩; exact ⟨_, fun _ => ⟨_,rfl⟩, rfl⟩)
  low := by
    have h : ∀ᶠ z in atBot, ∀ j, w.thread X z j = ⊤ :=
      eventually_all.mpr fun j => (X.later _).low
    exact h.mono fun _ e => (congrArg _ (funext e)).trans (w.weave_const _)
  high := by
    have h : ∀ᶠ z in atTop, ∀ j, w.thread X z j = ⊥ :=
      eventually_all.mpr fun j => (X.later _).high
    exact h.mono fun _ e => (congrArg _ (funext e)).trans (w.weave_const _)

lemma shear_error (v : OAI.NumberTheory.HeckeWeil.AR.Val L) {t} (t0 : 0 ≤ t) (h : ∀ j, |w.shift j| ≤ t) :
    error v X (w.shear X) ≤ 2*t * (v ⊤ - v ⊥) := by
  apply error_interleave _ _ _ t0
  · intro z
    dsimp only [shear]
    rw [← w.weave_const (X _)]
    apply w.weave_mono
    exact fun j => X.anti (add_le_add_right ((neg_le_abs _).trans (h j)) z)
  · intro z
    dsimp only [shear]
    rw [← w.weave_const (X _)]
    apply w.weave_mono
    intro j
    exact X.anti (by linarith only [(le_abs_self _).trans (h j)])

end Loom
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Weave ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Free ===
/-!
## Fresh classical moment benchmark
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

omit [FlagTheory.{u}] in
lemma exp_second {B : Type*} {u : Filter B} {s : B → ℝ}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b) (x : ℝ) :
    Tendsto (fun b => (exp (s b*x) - 1 - s b*x) / s b^2) u (𝓝 (x^2/2)) := by
  have h := (hs.mul_const x).abs
  rw [zero_mul, abs_zero] at h
  have g := hs.mul_const (|x|^3*(4/(6*3)))
  rw [zero_mul] at g
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ g)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have a := hp b
  have e := exp_bound hb (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_mul, abs_of_pos a] at e
  rw [Real.dist_eq, div_sub' (by positivity), abs_div,
    abs_of_pos (sq_pos_of_pos a), div_le_iff₀ (by positivity)]
  ring_nf at e ⊢
  exact e

namespace Bin
variable (b : Bin D)

/-- Prelimit classical mixture; total mass ≤1, very close. -/
def E := Read.mixture (fun i => D.law (some i)) (fun i => b.m_nn (some i) b.I.snd_mem)

lemma E_run (f) : b.E f = 𝔼 i, b.m (some i) b.I.snd * D.law (some i) f :=
  Read.mixture_run ..

lemma E_const (c) : b.E (fun _ => c) = b.I.d b.X.game.b * c := by
  rw [E_run, Lab.d_b, Finset.expect_mul]
  exact avg_congr fun i => by rw [D.law_const]; rfl

lemma E_center : b.E (fun w => D.X w - D.R w) = 0 := by
  simp [E_run, Read.sub, D.X_mean, D.R_mean]

def free (s : ℝ) := b.E (fun w => exp (s * (D.X w - D.R w)))

end Bin

namespace Frame
variable (r : Frame D)

lemma lim_E {f : Bin D → D.Ω → ℝ} {g} (h : ∀ w, Tendsto (fun b => f b w) r.u (𝓝 (g w))) :
    Tendsto (fun b => b.E (f b)) r.u (𝓝 (r.E g)) := by
  simp_rw [Bin.E_run, E_run]
  exact tendsto_avg fun i => (r.lim_ν (some i) ⊤).mul ((D.law _).limit h)

/-- Limiting second-order gain even for classical probe information. -/
def baseline := r.E (fun w => (D.X w - D.R w)^2 / 2)

lemma baseline_ge : (1 - δ p) / 2 ≤ r.baseline := by
  rw [baseline, ← r.E_const ((1 - δ p) / 2), E_run, E_run]
  refine avg_le fun i => mul_le_mul_of_nonneg_left ?_ (r.ν_nn ..)
  rw [D.law_const, Read.div]
  exact div_le_div_of_nonneg_right (D.variance i) (by norm_num)

lemma lim_free {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b => (b.free (b.t*c) - 1) / (b.t*c)^2) r.u (𝓝 r.baseline) := by
  have err : Tendsto (fun b => (1 - b.I.d b.X.game.b) / (b.t*c)^2) r.u (𝓝 0) := by
    have t := ((r.lim.pow 2).const_mul (K p)).div_const (c^2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at t
    refine squeeze_zero (fun b => div_nonneg (sub_nonneg.mpr b.btotal_le) (sq_nonneg _))
      (fun b => ?_) t
    have := b.pos
    field_simp
    linear_combination b.btotal_ge
  have main : Tendsto (fun b => b.E (fun w =>
      (exp (b.t*c*(D.X w - D.R w)) - 1 - b.t*c*(D.X w - D.R w)) / (b.t*c)^2))
      r.u (𝓝 r.baseline) :=
    r.lim_E (fun w => exp_second (r.lim_scale c) (fun b => mul_pos b.pos hc) _)
  rw [← sub_zero r.baseline]
  refine (main.sub err).congr fun b => ?_
  rw [Read.div, Read.sub, Read.sub, Read.mul, Bin.E_center, Bin.E_const, Bin.free]
  ring

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Free ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Tilt ===
/-!
## Comparing adjacent scales via tilted regret

Double the root response scale (but keep endpoint responses fixed).
Bias the corresponding tests by shifting the threshold forward
on each cell by θ times that slot's score. Such shifts will be
implemented by shearing. Here we prove the two simultaneous upper
bounds on the sum of biased cells. The comparison from the smaller
scale is pointwise in slots; from the larger it uses radial monotonicity
and an exercise inequality summed across slots.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame

private lemma walk {k : ℕ} (g : Fin k → Fin (k+1) → ℝ)
    (anti : ∀ j, Antitone (fun i => g i j)) (lo : ∀ i, g i 0 ≤ 0)
    (hi : ∀ i, 0 ≤ g i (Fin.last _)) :
    0 ≤ ∑ i, (g i i.succ - g i i.castSucc) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_sub_distrib, sub_nonneg, Fin.sum_univ_succ, Fin.sum_univ_castSucc
      (fun i : Fin (k+1) => g i i.succ), add_comm _ (∑ _, _)]
    exact add_le_add
      (Finset.sum_le_sum (fun i _ => anti _ Fin.castSucc_lt_succ.le))
      ((lo _).trans (hi _))

open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ) {c : ℝ}

def tilted (c z : ℝ) (x : r.Tan) :=
  ∑ j : D.Slot, r.cell n c 2 j (z + θ p * D.score j) x

lemma tilted_lower_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ r.Q n c 1 z x := by
  rw [tilted, ← sum_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  have sub : ((r.pane n j).slice x).snd ≤ r.strike n none (D.score j) :=
    (r.pane_snd n j) ▸ inf_le_right
  rw [cell, cell, D.localZ_shift, d_Q, d_Q, one_mul c]
  have := θ_pos p
  linear_combination θ p * r.double_on n none hc (D.score j) ((r.pane n j).slice x) sub

private def gapFn (c s : ℝ) (x y : r.Tan) :=
  (r.tails n (2*c) s y - r.tails n (2*c) s (x ⊓ y)) +
    (r.voices n c (x ⊓ y) - r.voices n (2*c) (x ⊓ y))

private lemma gapFn_inc (c s x) (I : Seg r.Tan) :
    I.d (r.gapFn n c s x) = (I.d (r.tails n (2*c) s) - (I.slice x).d (r.tails n (2*c) s)) +
      ((I.slice x).d (r.voices n c) - (I.slice x).d (r.voices n (2*c))) := by
  simp only [Seg.d, gapFn, Seg.slice, Seg.mk]
  ring

private lemma gapFn_sum (hc : 0 < c) (z x) :
    0 ≤ ∑ j, (r.pane n j).d (r.gapFn n c (D.localZ 1 z j) x) := by
  have hp : 0 < 2*c := by positivity
  refine walk (fun j k => r.gapFn n c (D.localZ 1 z j) x (r.wall n k)) ?_ ?_ ?_
  · intro k i j h
    exact add_le_add_left (r.tails_anti n hp (D.localZ_mono z h)
      (Seg.mk (show x ⊓ r.wall n k ≤ _ from inf_le_right))) _
  · intro j
    simp [gapFn]
  · intro j
    exact add_nonneg
      (sub_nonneg.mpr (r.tails_mono n hp _ inf_le_right))
      (sub_nonneg.mpr (r.voices_double n hc _))

lemma tilted_upper_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ 2 * r.Q n (2*c) 1 z x := by
  have hp : 0 < 2*c := by positivity
  have := ρ_pos p
  rw [tilted, ← sum_cell, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine (mul_nonneg this.le (r.gapFn_sum n hc z x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [gapFn_inc, r.pane_tails n hp, cell, cell, d_Q, d_Q, one_mul (2*c), D.localZ_shift]
  linear_combination ρ p * r.tails_dominates n hp (D.localZ 1 z j) ((r.pane n j).slice x) +
    ((r.pane n j).slice x).d (r.ν none) * D.localZ_eq 1 z j

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Tilt ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
