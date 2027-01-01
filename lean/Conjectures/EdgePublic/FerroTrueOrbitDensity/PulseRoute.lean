import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseModel

noncomputable section
namespace FTOD.Pulse
open Filter Finset
open scoped Matrix.Norms.L2Operator Classical Topology

variable {r : ℕ}

theorem heat_add (U : Fam r) (a b : ℝ) : heat (a+b) U = heat a U * heat b U := by
  funext l
  simp only [heat,add_smul,Pi.mul_apply]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left a).smul_right b)

theorem heat_zero (U : Fam r) : heat 0 U = 1 := by
  funext l
  simp [heat]

theorem heat_scale (U : Fam r) (s c : ℝ) : heat s (c • U) = heat (s*c) U := by
  funext l
  simp only [heat,Pi.smul_apply,smul_smul]

theorem heat_neg (U : Fam r) (s : ℝ) : heat s (-U) = heat (-s) U := by
  funext l
  simp [heat]

def Allowed (g : ℝ) (W : Fam r) : Prop :=
  W = 0 ∨ (∃ q, W = sw q) ∨
  ∃ (z : Site r) (i : Fin 3) (a : ℝ), |a| ≤ 1 ∧ |a| ≤ g ∧
    (W = a • sw (edge z i) ∨ ∃ q, W = a • sw (edge z i) + sw q)

inductive Route (r : ℕ) (g : ℝ) : ℝ → Fam r → Prop where
  | idle : Route r g 0 1
  | next {U : Fam r} {u : ℝ} (h : Route r g u U) {s : ℝ} (hs : 0 ≤ s)
      {W : Fam r} (hw : Allowed g W) :
      Route r g (u+s) (U*heat s (hh r g + W))

def Controls (r : ℕ) (g τ : ℝ) : Set (Box r) :=
  {v | ∃ t U, Route r g t U ∧ t ≤ τ ∧ ∀ l, read r l v = (U*heat (-t) (hh r g)) l - 1}

variable {g τ s : ℝ} {U : Fam r}

theorem Route.free (r : ℕ) (g : ℝ) (hs : 0 ≤ s) : Route r g s (heat s (hh r g)) := by
  simpa only [zero_add,one_mul,add_zero] using
    (Route.idle (r := r) (g := g)).next hs (W := 0) (.inl rfl)

theorem idle_ok (r : ℕ) (g : ℝ) (ht : 0 ≤ τ) : (0 : Box r) ∈ Controls r g τ := by
  refine ⟨0,1,Route.idle,ht,fun l => ?_⟩
  rw [neg_zero,heat_zero,mul_one,map_zero,Pi.one_apply,sub_self]

def initial (r : ℕ) (g s : ℝ) := move (embed r) (ad g) s

def Track (h : Obs r (Box r)) (g : ℝ) (u : ℕ → Op (Loc r))
    (a : ℝ → ℝ) (U : ℝ → Fam r) : Prop :=
  ∃ (F : ℝ → Obs r (Box r)) (C R : ℝ), 0 ≤ C ∧ 1 ≤ R ∧
    Jet h u (fun z => F z) ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      Grows (F z) C R ∧ Model (F z) (U z) (heat (-(a z)) (hh r g))

def Mild (g s : ℝ) : Prop := |s| * (2*(24*|g|)*1) ≤ 1/2

theorem initial_good (r : ℕ) (hm : Mild g s) : Good (embed r) (ad g) s :=
  (embed_grows r).good (rate_ad g) (by positivity) zero_le_one zero_le_one hm

theorem start_track (r : ℕ) (hm : Mild g s) :
    Track (initial r g s) g unitSeq (fun _ => s) (fun _ => heat s (hh r g)) := by
  refine ⟨fun _ => initial r g s,2*1,2*1,by norm_num,by norm_num,jet_zero _,?_⟩
  apply Eventually.of_forall
  intro z
  refine ⟨(embed_grows r).move (rate_ad g) (by positivity) zero_le_one le_rfl hm,?_⟩
  simpa only [initial,one_mul,mul_one,heat_neg] using
    embed_model.shift (split_ad g) (initial_good r hm)

variable {h : Obs r (Box r)} {u v : ℕ → Op (Loc r)}
    {a : ℝ → ℝ} {A : ℝ → Fam r}

theorem Track.congr (ht : Track h g u a A) {a' : ℝ → ℝ} {A' : ℝ → Fam r}
    (hu : ∀ i, i < 10 → u i = v i) (ha : ∀ z, a z = a' z) (he : ∀ z, A z = A' z) :
    Track h g v a' A' := by
  rw [← funext ha,← funext he]
  obtain ⟨F,C,R,hc,hr,hf,hh⟩ := ht
  exact ⟨F,C,R,hc,hr,hf.alter hu,hh⟩

theorem Track.step (ht : Track h g u a A) {P : Op (Loc r)}
    {d c : ℝ} {M : Fam r} {k : ℕ} (hk : 0 < k)
    (hp : Rate P d) (hd : 0 ≤ d) (hm : Split P M (c • (-hh r g))) :
    Track h g (rise u k P) (fun z => a z + z^k*c)
      (fun z => A z * heat (z^k) M) := by
  obtain ⟨F,C,R,hc,hr,hf,hh'⟩ := ht
  have hr' : 0 ≤ R := by linarith
  have hg := hh'.mono fun _ h₁ => h₁.1
  refine ⟨Jump F P k,2*C,2*R,by positivity,by linarith,
    hf.step hk (jump_step hk hp hd hc hr' hg),?_⟩
  filter_upwards [hh',jump_near hk d R] with z hx hu
  refine ⟨hx.1.move hp hd hc hr hu,?_⟩
  have he := hx.2.shift hm (hx.1.good hp hd hc hr' hu)
  rw [heat_scale,heat_neg,← heat_add,← neg_add,add_comm (z^k*c)] at he
  exact he

theorem Track.trial (ht : Track h g u a A)
    (hi : ∀ l, read r l (h 1) = 1)
    (hv : ∀ᶠ z in 𝓝[>] (0:ℝ), Route r g (a z) (A z) ∧ a z ≤ τ) :
    Trial (Controls r g τ) h 1 u := by
  obtain ⟨F,C,R,_,_,hf,hh'⟩ := ht
  refine ⟨fun z => F z,hf,?_⟩
  filter_upwards [hh',hv] with z hx hz
  refine ⟨a z,A z,hz.1,hz.2,fun l => ?_⟩
  rw [map_sub,hi,hx.2 _ _,Pi.mul_apply, Subalgebra.coe_one,Pi.one_apply,mul_one]

theorem initial_one (r : ℕ) (hm : Mild g s) (l : ℕ) :
    read r l (initial r g s 1) = 1 := by
  have he := embed_model.shift (split_ad g) (initial_good r hm)
  rw [one_mul,mul_one,heat_neg] at he
  rw [initial,he _ _,Subalgebra.coe_one,Pi.one_apply,mul_one,← Pi.mul_apply,
    ← heat_add,add_neg_cancel,heat_zero,Pi.one_apply]


structure Law (P : Op (Loc r)) (c : ℝ) (M : Fam r) (g : ℝ) : Prop where
  rate : ∃ d, 0 ≤ d ∧ Rate P d
  split : Split P M (c • (-hh r g))

variable {P Q : Op (Loc r)} {c d : ℝ} {M N : Fam r}

theorem Law.link (hP : Law P c M g) (hQ : Law Q d N g) :
    Law (P+Q) (c+d) (M+N) g := by
  obtain ⟨d₁,hd₁,h₁⟩ := hP.rate
  obtain ⟨d₂,hd₂,h₂⟩ := hQ.rate
  refine ⟨⟨_,add_nonneg hd₁ hd₂,Rate.plus h₁ h₂⟩,?_⟩
  rw [add_smul]
  exact hP.split.add hQ.split

theorem Law.reverse (hP : Law P c M g) : Law (-P) (-c) (-M) g := by
  obtain ⟨d₁,hd₁,h₁⟩ := hP.rate
  refine ⟨⟨_,hd₁,Rate.minus h₁⟩,?_⟩
  rw [neg_smul]
  exact hP.split.neg

set_option synthInstance.maxHeartbeats 100000 in
theorem Law.shrink (hP : Law P c M g) (b : ℝ) :
    Law (show Op (Loc r) from b • P) (b*c) (b • M) g := by
  obtain ⟨d₁,hd₁,h₁⟩ := hP.rate
  refine ⟨⟨|b| * d₁,by positivity,Rate.scale h₁ b⟩,?_⟩
  rw [← smul_smul]
  exact hP.split.scale b

theorem law_ad (r : ℕ) (g : ℝ) : Law (ad g) 1 (hh r g) g := by
  refine ⟨⟨24 * |g|,by positivity,rate_ad g⟩,?_⟩
  rw [one_smul]
  exact split_ad g

theorem law_left (p : Pair r) (g : ℝ) : Law (left p) 0 (sw p) g := by
  refine ⟨⟨1,zero_le_one,rate_left p⟩,?_⟩
  rw [zero_smul]
  exact split_left p

theorem Track.link (ht : Track h g u a A) {k : ℕ} (hk : 0 < k)
    (hp : Law P c M g) :
    Track h g (rise u k P) (fun z => a z + z^k*c)
      (fun z => A z * heat (z^k) M) := by
  obtain ⟨d',hd',hr'⟩ := hp.rate
  exact ht.step hk hr' hd' hp.split

set_option synthInstance.maxHeartbeats 100000 in
theorem Track.stretch (ht : Track h g u a A) {k : ℕ} (hk : 0 < k)
    (hp : Law P 1 M g) (c : ℝ) :
    Track h g (rise u k (c • P)) (fun z => a z + z^k*c)
      (fun z => A z * heat (z^k*c) M) := by
  have he := ht.link hk (hp.shrink c)
  simpa only [mul_one,heat_scale] using he

theorem law_perturb (g : ℝ) (hp : Law P 0 M g) :
    Law (ad g + P) 1 (hh r g + M) g := by
  simpa only [add_zero] using (law_ad r g).link hp

theorem fixed_window (r : ℕ) (g : ℝ) {t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    (hm : t*(2*(24*|g|)*1) ≤ 1/2) :
    Window (Controls r g τ) (initial r g) 1 (ad g) t := by
  have ha (s : ℝ) (hs : |s| < t) (v : Loc r) :=
    (embed_grows r).deriv_move (rate_ad g) (by positivity) zero_le_one zero_le_one hm hs v
  refine ⟨ht,ad_one _,fun v => (ha 0 (by simpa using ht) v).continuousAt,?_,idle_ok _ _ hτ⟩
  intro s hs v
  exact ha s (abs_lt.mpr ⟨by linarith [hs.1],hs.2⟩) v

theorem initial_zero (r : ℕ) (g : ℝ) : initial r g 0 = embed r := by
  apply LinearMap.ext
  intro v
  exact (initial_good r (g := g) (s := 0) (by simp [Mild])).zero _

end FTOD.Pulse
