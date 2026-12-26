import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup036

-- Configure
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma origin : 0 < zeroCut := by norm_num [zeroCut]
lemma order1 : zeroCut ≤ highCut := by norm_num [zeroCut,highCut]
lemma order2 : highCut ≤ lowMark := by norm_num [highCut,lowMark]
lemma order3 : lowMark ≤ highMark := by norm_num [lowMark,highMark]
lemma order4 : highMark < 1 := by norm_num [highMark]
lemma order5 : zeroCut ≤ lowMark := order1.trans order2
lemma order6 : highCut ≤ highMark := order2.trans order3

lemma Base.land (h : Base J W c) :
    ∀ᶠ N in atTop, Mark.Field (root N) N (core W N) :=
  h.event_field origin (order5.trans (order3.trans order4.le))

lemma mark_pool : ∀ᶠ N in atTop, Mark.Pool (root N) N (marks N) :=
  pool order5 order4.le

lemma sieve_pool : ∀ᶠ N in atTop, Mark.Pool (root N) N (sieve N) :=
  pool le_rfl (order6.trans order4.le)

lemma Base.loaded (h : Base J W c) (hb : 0 ≤ b) :
    ∃ f : ℕ → ℝ, grow (b+25) f ∧ ∀ᶠ N in atTop,
      law N (num b N) (Mark.column (marks N) (core W N)) (main1 W c N) (sigma highMark N) (f N) := by
  obtain ⟨d,A,hd,hA,he⟩ := h.easy
  let e := fun N => A*((num b N:ℝ)+1)
  have hg : grow b e := ((grow_num hb).pair ((grow_const zero_le_one).up hb)).left hA.le
  have hp := origin.trans_le (order5.trans order3)
  refine ⟨_,tax_size hg,?_⟩
  filter_upwards [(pw_grow (-highMark)).lt_const (by linarith) hd,grow_ll.nn,
    h.land,mark_pool] with N hu hn hf ho
  exact h.law1 (he _ (pw_pos _ _).le hu.le _ _) (hg:=ho)
    (by unfold e;positivity) hn hf

lemma Base.cheap (h : Base J W c) (hf : grow b f) (ha : 100 ≤ a) :
    ∀ᶠ N in atTop, ∀ M, middle N M →
      lowCost M (sigma highMark N) (f N) (shiftMax a N) +
        |alpha W c N| * refErr a N ≤ charge a N := by
  have hl := hf.low (pw_grow (220*a)) order4 (-(16*a))
  have hr := ((pw_grow (-(16*a))).add (h.abs_alpha.mul (pw_grow (-(16*a))))).le
    (show max (-(16*a)) (0+ -(16*a)) < -(12*a) by rw [max_lt_iff];constructor <;> linarith)
  filter_upwards [hl,hr] with N hh hx M hm
  exact (add_le_add_left (hh M hm) _).trans hx

def Setup (W : ℕ → ℝ) (c a b d : ℝ) (N M : ℕ) : Prop :=
  ∃ E : ℝ, Mark.Ready (core W N) N (num b N) (root N) M (num (200*a) N)
    (num (9*a) N) (num (220*a) N) (sky N) (length N) (top lowMark N) (top highMark N)
    (top zeroCut N) (top highCut N) (shiftMax a N) (roof N) (sigma highMark N) (pw d N)
    (main1 W c N) E (refErr a N) (refCost N) (charge a N) (saving N)

theorem Base.setup (h : Base J W c) (ha : 100 ≤ a) (hb : 0 ≤ b) (hd : 200 ≤ d) :
    ∀ᶠ N in atTop, ∀ M, middle N M → Setup W c a b d N M := by
  obtain ⟨e,he,hg⟩ := h.loaded hb
  have hz : 0 ≤ 220*a := by linarith
  filter_upwards [h.land,mark_pool,sieve_pool,apart (d:=zeroCut) (c:=highMark) order2,
    room order5 order3 order4.le hz,room le_rfl order1 (order6.trans order4.le) hz,
    grow_ll.nn,reference ha hb,pad ha,headroom ha,roof_safe (200*a) (by linarith),
    he.nn,hg,h.cheap he ha,price h.prices hd ha]
    with N h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 M hm
  exact ⟨e N,h0,h1,h2,h3,h4,h5,top_one _ _,top_one _ _,
    fun _ hp => belt_test order6 h6 hp,h7 M hm,h8 M hm,h9.1,h10.1,h9.2,
    pw_pos _ _,(pw_pos _ _).le,h11,h12,h13 M hm,h14 M hm⟩
end Scale

end DM
end

-- FinishScale
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def mag (W : ℕ → ℝ) (c d : ℝ) (N : ℕ) := Mark.width N (pw d N) (alpha W c N)
def dim (W : ℕ → ℝ) (c d a : ℝ) (N : ℕ) :=
  Mark.dark (num (5*a) N) (pw (-a) N) (mag W c d N) (accuracy a N)

lemma Base.width (h : Base J W c) (hd : 200 ≤ d) : grow (2+d) (mag W c d) := by
  have hh := (grow_log.sq.left (by norm_num : (0:ℝ) ≤ 64)).mul (pw_grow d)
  exact (hh.up (show 1+1+d ≤ 2+d by linarith)).pair
    (h.abs_alpha.up (by linarith))

lemma Base.dim (h : Base J W c) (hb : 1 ≤ b) (hd : 200 ≤ d) (ha : d+b+10 ≤ a) :
    ∀ᶠ N in atTop, Scale.dim W c d a N ≤ pw (-b) N := by
  have h1 := (h.width hd).pair ((grow_const zero_le_one).up (show 0 ≤ 2+d by linarith))
  have h2 := (pw_grow (-a)).left (by norm_num : (0:ℝ) ≤ 1320)
  have h3 := (grow_tol (grow_const Window.dy_pos.le) a (5*a)).left (by norm_num : (0:ℝ) ≤ 80)
  have h4 := (grow_num (show 0 ≤ 5*a by linarith)).mul
    (((pw_grow (-(8*a))).left (by norm_num : (0:ℝ) ≤ 2)).left (by norm_num : (0:ℝ) ≤ 40))
  apply ((h1.mul (h2.pair (h3.up (by linarith)))).add h4).le
  rw [max_lt_iff]
  constructor <;> linarith

def sampled (W : ℕ → ℝ) (c d : ℝ) (N : ℕ) :=
  Mark.target (marks N) (core W N) (pw d N) (alpha W c N)

def corrected (W : ℕ → ℝ) (c d : ℝ) (N : ℕ) (e : ℕ → ℂ) :=
  Sound.column (root N) (fun m => sampled W c d N m - e m)

lemma roof_safe_large (a : ℝ) (ha : 0 ≤ a) : ∀ᶠ N : ℕ in atTop,
    2 * (N:ℝ)^2 + 16 + 16*num a N ≤ roof N := by
  filter_upwards [(grow_num ha).lt_nat,eventually_ge_atTop 20] with N hn hN
  have hh : (20:ℝ) ≤ N := by exact_mod_cast hN
  have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg (N:ℝ))
  unfold roof
  nlinarith

def tests (W : ℕ → ℝ) (c d b : ℝ) (N M : ℕ) (e : ℕ → ℂ) : Prop :=
  (∀ n, ‖e n‖ ≤ saving N) ∧
  ∀ a : Sound, (a.q:ℝ) ≤ pw b N → |a.t| ≤ 2 * (N:ℝ)^2 →
    ‖∑ n ∈ block M, corrected W c d N e n * a.val n‖ / M ≤ pw (-b) N

theorem Base.cancel (h : Base J W c) (hd : 200 ≤ d) (hb : 1 ≤ b) :
    ∀ᶠ N in atTop, ∀ M, middle N M → ∃ e : ℕ → ℂ, tests W c d b N M e := by
  let a := d+b+10
  have ha : 100 ≤ a := by unfold a;linarith
  filter_upwards [h.setup ha (by linarith : 0 ≤ b) hd,cover ha,tiny_size (d:=a) (by linarith),
    h.dim hb hd (show d+b+10 ≤ a from le_rfl),roof_safe_large (5*a) (by linarith)]
    with N hs hi ht hh hu M hm
  obtain ⟨E,H⟩ := hs M hm
  obtain ⟨hi,h1,h2,h3⟩ := hi M hm
  have ho : off (root N) (num b N) (roof N) (accuracy a N) (roughBlock (root N) M) :=
    fun i j hx hy he => (H.ref.off i j hx hy he).trans h2
  have hw : ∀ n ∈ roughBlock (root N) M, ‖sampled W c d N n‖ ≤ mag W c d N := fun n hn =>
    Mark.target_size H.base H.mark H.clip (sifted_block _ _ _ hn).1
      ((mem_Ioc.mp (mem_filter.mp hn).1).2.trans hm.upper) _
  have h0 : 0 ≤ mag W c d N := by
    have hB := pw_pos d N
    unfold mag Mark.width
    positivity
  obtain ⟨e,he,hy⟩ := residual hm.pos (num_pos (5*a) N) (pw_pos _ _)
    ht.1 (ht.2 _ hm) hw h0 hi H.peaks ho H.ref.q (pw_pos _ _).le h3 h1
  refine ⟨e,he,fun w hw' hq => ?_⟩
  exact (hy w (Nat.cast_le.mp (hw'.trans (pw_num _ _)))
    ((add_le_add_left (add_le_add_left hq _) _).trans hu)).trans hh
end Scale

end DM
end
