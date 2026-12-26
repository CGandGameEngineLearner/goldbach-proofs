import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup040

-- FamilyFit
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open OGP.Gain (Family Column Saves shortPoly clip)

def family (r : ℕ → ℝ) : Family := fun N h M Z =>
  middle N M ∧ ∃ (g : ℕ → ℂ) (u : ℕ), fine (r N) N M g ∧
    (∀ n ∈ block M, ‖g n‖ ≤ 1) ∧
    ∀ n ∈ block M, (if n.Coprime h then (1:ℂ) else 0)*Z.value n =
      if n ≤ u then g n else 0

lemma char_form (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n:ℂ) ^ (((t + 0:ℝ):ℂ)*Complex.I) = ph (t*Real.log n) := by
  rw [add_zero,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),ph,
    Complex.ofReal_mul,Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
  congr 1
  ring

lemma family_saves {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Saves (family r) := by
  intro A B _ hB
  filter_upwards [fine.initialRange (A:=A) hr hB,tlog.eventually_gt_atTop 0] with N he hl
  intro L h q M Z _ _ _ hq ha hZ χ t ht
  obtain ⟨hm,g,u,hf,hg,hu⟩ := hZ
  let w : Sound := ⟨q,hq,χ,t⟩
  have hq' : (w.q:ℝ) ≤ pw A N := by rw [pw_eq hl];exact ha
  refine le_of_eq_of_le ?_ ((he M hm g hf hg w hq' ht u).trans_eq (pw_eq hl _))
  rw [shortPoly,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
  congr 2
  refine sum_congr rfl fun n hn => ?_
  rw [mul_assoc _ _ (Z.value n),hu n hn,char_form n (block_pos hn)]
  dsimp only [w,Sound.val]
  ring

def addr (n : ℕ) := 2 ^ (Nat.log 2 (n-1))

lemma addr_block (hm : OGP.Gain.Long.dyadic M) (hn : n ∈ block M) : addr n = M := by
  obtain ⟨j,rfl⟩ := hm
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
  have he : Nat.log 2 (n-1) = j := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    (by rw [pow_succ'];omega)
  rw [addr,he]

lemma addr_dyadic (n : ℕ) : OGP.Gain.Long.dyadic (addr n) := ⟨_,rfl⟩
lemma addr_pos (n : ℕ) : 0 < addr n := by unfold addr;positivity

lemma self_block (hn : 1 < n) : n ∈ block (addr n) := by
  have hl := Nat.pow_log_le_self 2 (by omega : n-1 ≠ 0)
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-1)
  rw [pow_succ'] at hh
  rw [block,mem_Ioc,addr]
  omega
end Scale

end DM
end

-- BroadEst
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open OGP.Gain.Long (Broad floorSize)

lemma grow.times_top (hf : grow a f) (hbc : b < c) (hc : 0 < c) :
    ∀ᶠ N in atTop, f N * top b N ≤ top c N := by
  filter_upwards [hf.le (show a < a+1 by linarith),grow_ll.nn,
    ((grow_ll.left (le_max_left 0 (a+1))).add (pw_grow b)).le
      (max_lt hc hbc)] with N he hn hh
  refine (mul_le_mul_of_nonneg_right he (top_pos _ _).le).trans ?_
  unfold top pw
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr ((add_le_add_left
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hn) _).trans hh)

lemma top_short (ha : a < 1) :
    ∀ᶠ N in atTop, ∀ M, middle N M → top a N ≤ M := by
  filter_upwards [arbitrary ha 2,tlog.eventually_gt_atTop 0] with N hh hn M hm
  refine le_of_sq_le_sq (le_trans ?_ hm.broad) (Nat.cast_nonneg M)
  rw [top,← Real.exp_nat_mul,Nat.cast_ofNat,← top_eq hn]
  exact Real.exp_le_exp.mpr hh.le

def eta : ℝ := 1/2

lemma broad_est : ∀ᶠ N in atTop, ∀ M, middle N M → Broad eta N M := by
  have h0 : (0:ℝ)<98/100 := by norm_num
  have h1 : 1-eta/8 < 98/100 := by norm_num [eta]
  have h2 : 1/2-eta/8 < 98/100 := by norm_num [eta]
  filter_upwards [(top_big h0).eventually_ge_atTop 16,
    (pw_big h0).eventually_ge_atTop 100,arbitrary h1 1000000,arbitrary h2 2,
    grow_log.tall h0,top_short (by norm_num : (98:ℝ)/100 < 1),
    tlog.eventually_gt_atTop 0] with N hmin h2' hg hv hl hm ht M hs
  have hx := hm M hs
  refine ⟨hmin,?_,?_,?_,hl.le,hx⟩
  · unfold floorSize top
    rw [← Real.exp_mul]
    linarith [Real.add_one_le_exp (pw (98/100) N * (1/50))]
  · unfold floorSize top
    rw [← Real.exp_mul,← pw_eq ht]
    apply Real.exp_le_exp.mpr
    linarith
  · refine le_trans ?_ hx
    rw [← pw_eq ht]
    exact Real.exp_le_exp.mpr hv.le

lemma rough_cut (hl : 0 ≤ ll N) (ht : 0 < Real.log N) :
    ⌊Real.exp (Real.log N ^ (1/2-eta/16))⌋₊ ≤ root N := by
  rw [← pw_eq ht]
  exact Nat.floor_mono (top_mono hl (by norm_num [zeroCut,eta] : 1/2-eta/16 ≤ zeroCut))

lemma beta_room : ∀ᶠ N : ℕ in atTop,
    Real.log N*(2*floorSize N) ≤ top lowMark N := by
  filter_upwards [(grow_log.right (by norm_num : (0:ℝ) ≤ 2)).times_top
    (by norm_num [lowMark] : 98/100 < lowMark) (by norm_num [lowMark])] with N hn
  rw [← mul_assoc];exact hn
end Scale

end DM
end

-- Piecewise
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def useAt (N n : ℕ) := 1 < n ∧ middle N (addr n)

def assembled (W : ℕ → ℝ) (c d : ℝ) (N : ℕ) (e : ℕ → ℂ) (n : ℕ) :=
  if useAt N n then corrected W c d N e n else 0

lemma assembled_on {e : ℕ → ℂ} (hm : middle N M)
    (ha : OGP.Gain.Long.dyadic M) (hn : n ∈ block M) :
    assembled W c d N e n = corrected W c d N e n :=
  ite_eq_left (show useAt N n from ⟨lt_of_le_of_lt hm.pos (mem_Ioc.mp hn).1,
    by rwa [addr_block ha hn]⟩)

lemma assembled_sup {e : ℕ → ℂ} (hn : assembled W c d N e n ≠ 0) :
    useAt N n ∧ Rough (root N) n := by
  refine ⟨?_,?_⟩
  · by_contra hu
    simp [assembled,hu] at hn
  · by_contra hu
    simp [assembled,corrected,Sound.column,hu] at hn

def well (W : ℕ → ℝ) (c d b : ℝ) (N : ℕ) (e : ℕ → ℂ) : Prop :=
  (∀ n, ‖e n‖ ≤ saving N) ∧
  ∀ M, OGP.Gain.Long.dyadic M → middle N M → fine b N M (assembled W c d N e)

theorem Base.uniform (h : Base J W c) (hd : 200 ≤ d) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ᶠ N in atTop, ∃ e, well W c d (r N) N e := by
  refine diagonal (fun N b => ∃ e, well W c d b N e) (fun b hb => ?_)
  filter_upwards [h.cancel hd hb] with N hN
  have ex (M : ℕ) : ∃ e : ℕ → ℂ, (∀ n, ‖e n‖ ≤ saving N) ∧
      (middle N M → tests W c d b N M e) := by
    by_cases hm : middle N M
    · obtain ⟨e,he⟩ := hN M hm
      exact ⟨e,he.1,fun _ => he⟩
    · exact ⟨fun _ => 0,fun _ => by simp only [norm_zero];exact (pw_pos _ _).le,
        fun hu => (hm hu).elim⟩
  choose e he hh using ex
  let E := fun n => e (addr n) n
  refine ⟨E,fun n => he _ _,?_⟩
  intro M ha hm a hq ht
  refine le_of_eq_of_le ?_ ((hh M hm).2 a hq ht)
  congr 2
  refine sum_congr rfl fun n hn => ?_
  rw [assembled_on hm ha hn]
  simp only [corrected,Sound.column,E,addr_block ha hn]

def scale (d : ℝ) (N : ℕ) := pw (d+4) N

lemma Base.bound_ass (h : Base J W c) (hd : 200 ≤ d) :
    ∀ᶠ N in atTop, 1 ≤ scale d N ∧ ∀ b e, well W c d b N e →
      ∀ n, ‖assembled W c d N e n‖ ≤ scale d N := by
  have ht := ((h.width hd).add (pw_grow (-1/100))).le
    (show max (2+d) (-1/100) < d+4 by rw [max_lt_iff];constructor <;> linarith)
  filter_upwards [ht,h.land,mark_pool,(pw_big (show 0 < d+4 by linarith)).eventually_ge_atTop 1]
    with N hn hf hp hu
  refine ⟨hu,fun b e he n => ?_⟩
  by_cases ha : assembled W c d N e n = 0
  · rw [ha,norm_zero]; exact (pw_pos _ _).le
  obtain ⟨⟨h1,hm⟩,hr⟩ := assembled_sup ha
  have hb := ((mem_Ioc.mp (self_block h1)).2.trans hm.upper)
  rw [assembled_on hm (addr_dyadic _) (self_block h1),corrected,Sound.column,ite_eq_left hr]
  exact (norm_sub_le ..).trans ((add_le_add (Mark.target_size hf hp (pw_pos d N)
    (Nat.zero_lt_of_lt h1) hb _) (he.1 n)).trans hn)
end Scale

end DM
end

-- PackedColumns
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open OGP.Gain (Column clip Saves)
open OGP.Gain.Long (Fits)

lemma norm_scale (hx : 1 ≤ x) (z : ℂ) :
    ‖z / (x:ℂ)‖ = ‖z‖ / x := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hx)]

lemma fine.down {g : ℕ → ℂ} (hf : fine b N M g) (hx : 1 ≤ x) :
    fine b N M (fun n => g n / (x:ℂ)) := by
  intro a hq ha
  simp only [div_mul_eq_mul_div,← sum_div,norm_scale hx]
  exact (div_le_div_of_nonneg_right (div_le_self (norm_nonneg _) hx)
    (Nat.cast_nonneg _)).trans (hf a hq ha)

lemma Base.packed (h : Base J W c) (hd : 200 ≤ d) {r : ℕ → ℝ} :
    ∀ᶠ N in atTop, ∀ e, well W c d (r N) N e →
      ∃ Z : Column, Fits (family r) eta N Z ∧
        ∀ n, Z.value n = assembled W c d N e n / scale d N := by
  filter_upwards [broad_est,h.bound_ass hd,grow_log.le_bot origin,grow_ll.nn,
    tlog.eventually_gt_atTop 0] with N hb hh hl hu ht e he
  let Z : Column := ⟨fun n => assembled W c d N e n / scale d N,fun n => by
    rw [norm_scale hh.1,div_le_one (zero_lt_one.trans_le hh.1)]
    exact hh.2 _ e he n⟩
  have hs (n : ℕ) (hn : Z.value n ≠ 0) : useAt N n ∧ Rough (root N) n :=
    assembled_sup (W:=W) (c:=c) (d:=d) (e:=e) (by intro he;simp [Z,he] at hn)
  have hc (t : ℕ) (h1 : 1 ≤ t) (ht : (t:ℝ) ≤ Real.log N) (m : ℕ) (hn : Z.value m ≠ 0) :
      m.Coprime t := (hs m hn).2.cop (Nat.zero_lt_of_lt (hs m hn).1.1)
        h1 (Nat.cast_le.mp (ht.trans hl))
  refine ⟨Z,⟨?_,hc⟩,fun _ => rfl⟩
  intro t h1 _ h2
  refine ⟨by by_contra hn;exact (lt_irrefl 1) (hs _ hn).1.1,?_⟩
  rintro M _ ha ⟨m,hm,hne⟩
  have hm' := (hs m hne).1.2
  rw [addr_block ha hm] at hm'
  refine ⟨hb _ hm',?_,?_⟩
  · intro u
    refine ⟨hm',Z.value,u,(he.2 M ha hm').down hh.1,fun n _ => Z.bound n,?_⟩
    intro n _
    by_cases hn : Z.value n = 0
    · simp [clip,hn]
    · rw [ite_eq_left (hc t h1 h2 n hn),one_mul]; rfl
  · exact fun n _ hn p hp => (rough_cut hu ht).trans_lt ((hs n hn).2 p hp)

theorem Base.long (h : Base J W c) (hd : 200 ≤ d) :
    ∃ A : OGP.Gain.Family, Saves A ∧ ∀ᶠ N in atTop,
      ∃ (Z : Column) (e : ℕ → ℂ), Fits A eta N Z ∧ (∀ n, ‖e n‖ ≤ saving N) ∧
        ∀ n, Z.value n = assembled W c d N e n / scale d N := by
  obtain ⟨r,hr,hi⟩ := h.uniform hd
  refine ⟨family r,family_saves hr,?_⟩
  filter_upwards [hi,h.packed hd (r:=r)] with N he hp
  obtain ⟨e,he⟩ := he
  obtain ⟨Z,hz,hh⟩ := hp e he
  exact ⟨Z,e,hz,he.1,hh⟩
end Scale

end DM
end

-- LargeTests
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

open OGP.Shift
open DeltaTransfer (Cancellation)

variable {W V : ℕ → ℝ} {f g : ℕ → ℂ} {H X A B p j k E : ℕ} {s : Finset ℕ} {R C : ℝ}

structure Dom (W : ℕ → ℝ) (f : ℕ → ℂ) : Prop where
  bd : ∀ n, ‖f n‖ ≤ W n
  unit : f 1 = 1
  mul : ∀ m n : ℕ, m.Coprime n → f (m*n) = f m * f n

def Robust (W : ℕ → ℝ) := ∀ A : ℕ, ∃ B : ℕ, 0 < B ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ Icc 1 H →
    ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
    Cancellation s g (2*((H:ℝ)/(Real.log H)^B)) →
    ∀ f : ℕ → ℂ, Dom W f → ‖∑ n ∈ s, f n * g n‖ ≤ C * (H/(Real.log H)^A)

lemma Dom.bare (hf : Dom W f) (hg : ∀ n, ‖g n‖ ≤ 1) (s : Finset ℕ) :
    ‖∑ n ∈ s, f n * g n‖ ≤ ∑ n ∈ s, W n := by
  refine (norm_sum_le ..).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg n)).trans (hf.bd _)

def offPrime (p : ℕ) (f : ℕ → ℂ) (n : ℕ) := if p ∣ n then 0 else f n

lemma Dom.off (hf : Dom W f) (hp : p.Prime) :
    Dom (OGP.cut p W) (offPrime p f) := by
  refine ⟨fun n => ?_,by simp [offPrime,hp.not_dvd_one,hf.unit],?_⟩
  · unfold offPrime OGP.cut
    split
    · simp
    · exact hf.bd n
  intro a b hab
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;>
    simp [offPrime,hp.dvd_mul,ha,hb,hf.mul a b hab]

lemma Dom.split (hf : Dom W f) (hp : p.Prime) (hs : s ⊆ Icc 1 X) (g : ℕ → ℂ) :
    ‖∑ n ∈ s, f n * g n‖ ≤ ∑ j ∈ range (X+1), W (p^j) *
      ‖∑ m ∈ pieces X p j s, offPrime p f m * g (p^j*m)‖ := by
  rw [piece_sum hp hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have he : (∑ m ∈ pieces X p j s, f (p^j*m) * g (p^j*m)) =
      f (p^j) * ∑ m ∈ pieces X p j s, offPrime p f m * g (p^j*m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hpm := (mem_filter.mp hm).2.1
    rw [hf.mul _ _ ((hp.coprime_iff_not_dvd.mpr hpm).pow_left _),mul_assoc,
      offPrime,ite_eq_right hpm]
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (hf.bd _) (norm_nonneg _)

lemma robust_power (hw : Weight W) (hd : Power W) : Robust W := by
  intro A
  refine ⟨A+(A+8)*3,by omega,2+2^15,by norm_num,?_⟩
  filter_upwards [log_lim.eventually_ge_atTop 1,eventually_ge_atTop 1] with H hl hx
  intro s hs g hg hc f hf
  have hl0 : 0 < Real.log H := zero_lt_one.trans_le hl
  have hm : (∑ n ∈ s, (DeltaTransfer.d n:ℝ)^4) ≤ (H:ℝ) * (1+Real.log H)^15 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (DeltaTransfer.moment hx)
  have he (n) : ‖f n‖ ≤ (DeltaTransfer.d n:ℝ)^2 := by
    have h := envelope hw hd n
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.pos _)] at h
    exact (hf.bd _).trans h
  refine (DeltaTransfer.transfer (fun n hn => (mem_Icc.mp (hs hn)).1) hg (by positivity)
    (K := (Real.log H)^(A+8)) (by positivity) hc f he hf.unit hf.mul).trans ?_
  exact (add_le_add_right (div_le_div_of_nonneg_right hm (sq_nonneg _)) _).trans
    (power_budget hl (Nat.cast_nonneg H) A)

end DM
end

-- BackPrime
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

open OGP.Shift
open DeltaTransfer (Cancellation)

variable {W V : ℕ → ℝ} {f g : ℕ → ℂ} {H X A B p j k E : ℕ} {s : Finset ℕ} {R C : ℝ}

lemma cancel_slice (hp : p.Prime) (hj : j ∈ range (H+1)) (hs : s ⊆ Icc 1 H)
    (hl : 2 ≤ Real.log H) (hc : Cancellation s g (2*((H:ℝ)/(Real.log H)^(B+1)))) :
    Cancellation (pieces H p j s) (fun m => g (p^j*m)) (2*((H:ℝ)/(Real.log H)^B)) := by
  intro f hf hu hm
  rw [← exactPart_sum hp hj hs]
  have hl0 : 0 < Real.log H := by linarith
  refine (exactPart_bound hp j ⟨hf,hu,hm⟩ hc (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [pow_succ,← div_div,← mul_div_assoc,div_le_iff₀ hl0,mul_comm]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

lemma budget_drop (hl : 2 ≤ Real.log H) (A : ℕ) :
    OGP.Shift.budget (-(A:ℝ)) A H H ≤ 2*((H:ℝ)/(Real.log H)^A) := by
  have h1 : 1 ≤ Real.log H := by linarith
  unfold OGP.Shift.budget
  rw [two_mul]
  refine add_le_add ?_ le_rfl
  rw [div_eq_mul_inv (H:ℝ),← Real.rpow_natCast,← Real.rpow_neg (by linarith : 0 ≤ Real.log H)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
lemma Robust.restore (hw : Weight W) (hp : p.Prime) (hexp : Exponential p W)
    (ih : Robust (OGP.cut p W)) : Robust W := by
  intro A
  have hv := cut_weight hw hp hexp
  obtain ⟨D,hD,hd'⟩ := hv.upper
  obtain ⟨δ,hd,ht⟩ := hexp
  obtain ⟨E,hE⟩ := exists_nat_gt ((A:ℝ) / δ)
  have ha : (A:ℝ) ≤ E * δ := ((div_lt_iff₀ hd).mp hE).le
  obtain ⟨B,_,C,hC,hq⟩ := ih (A+E)
  let T := 1 + ∑' j, tail p W δ j
  have hT : 0 < T := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (tail_pos hw _ _))
  refine ⟨B+1,Nat.succ_pos _,T*(C+D)*2,by positivity,?_⟩
  filter_upwards [hq,log_lim.eventually_ge_atTop 2] with H hu hl
  intro s hs g hg hc f hf
  have hl0 : 0 < Real.log H := by linarith
  have hsum : ∑ j ∈ range (H+1), tail p W δ j ≤ T :=
    (Summable.sum_le_tsum _ (fun i _ => tail_pos hw _ _ i) ht).trans (le_add_of_nonneg_left one_pos.le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_drop hl A) (by positivity : 0 ≤ T*(C+D)))
  rw [mul_assoc]
  refine (hf.split hp hs g).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (by positivity) (budget_pos hl _ _ _))))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hs' : pieces H p j s ⊆ Icc 1 (H/p^j) := filter_subset _ _
  have hsH := hs'.trans (Icc_subset_Icc_right (Nat.div_le_self H (p^j)))
  have hg' : ∀ m : ℕ, ‖g (p^j*m)‖ ≤ 1 := fun m => hg _
  refine piece_bound hw hp hl le_rfl ha hd j (norm_nonneg _) hC hD ?_ ?_
  · refine (hu _ hsH _ hg' (cancel_slice hp hj hs hl hc) _ (hf.off hp)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le
  refine ((hf.off hp).bare hg' _).trans ?_
  have hi : pieces H p j s ⊆ Ioc 0 (H/p^j) := by
    intro n hn
    exact mem_Ioc.mpr (mem_Icc.mp (hs' hn))
  exact (sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => hv.pos n)).trans (hd' _)

theorem robust_weight (hw : Weight W) (he : ∀ p : ℕ, p.Prime → Exponential p W)
    (P : ℕ) (hd : ∀ p : ℕ, P ≤ p → p.Prime → ∀ n : ℕ, W (p^n) ≤ (n+1:ℝ)^2) :
    Robust W := by
  induction P generalizing W with
  | zero => exact robust_power hw fun p hp => hd p (Nat.zero_le _) hp
  | succ p ih =>
    by_cases hp : p.Prime
    · refine Robust.restore hw hp (he p hp) (ih (cut_weight hw hp (he p hp))
        (fun q hq => cut_exp hw p (he q hq)) ?_)
      intro q hq hpr n
      rcases eq_or_lt_of_le hq with rfl|h
      · rcases n with _|n
        · simp [OGP.cut,hpr.not_dvd_one,hw.one]
        · rw [OGP.cut,ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero _))]
          positivity
      · exact (cut_le hw p _).trans (hd q h hpr n)
    · exact ih hw he fun q hq hpr => hd q
        (lt_of_le_of_ne hq (fun h => hp (h.symm ▸ hpr))) hpr

theorem robust_form {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    (f : Form N k χ a) : Robust (wt k a) := by
  obtain ⟨P,hp⟩ := f.ramanujan
  exact robust_weight f.weights (fun _ => f.exponential) P hp

end DM
end

-- Absorb
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

open OGP.Shift
open DeltaTransfer (Cancellation)

variable {W V : ℕ → ℝ} {f g : ℕ → ℂ} {H X A B p j k E : ℕ} {s : Finset ℕ} {R C : ℝ}

open Scale (grow_const pw_grow pw_neg pw_eq pw_one)

lemma Cancellation.on_set (hc : Cancellation s g R) (he : ∀ n ∈ s, f n = g n) :
    Cancellation s f R := by
  intro a h1 h2 h3
  refine le_of_eq_of_le ?_ (hc a h1 h2 h3)
  exact congrArg norm (sum_congr rfl fun n hn => by rw [he n hn])

lemma robust_absorb {D : ℝ} (ha : D+1 < A) (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, C * (H / Real.log H ^ A) * Scale.pw D H ≤ (H:ℝ)/Real.log H := by
  have hh := (((grow_const hC.le).mul (pw_grow (-(A:ℝ)))).mul (pw_grow D)).le
    (show 0+ -(A:ℝ)+D < -1 by linarith)
  filter_upwards [hh,log_lim.eventually_gt_atTop 0] with H he hl
  rw [pw_neg,pw_eq hl,Real.rpow_natCast,pw_neg,pw_one hl] at he
  convert mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H) using 1 <;> ring

def applicable (W : ℕ → ℝ) (D : ℝ) (B H : ℕ) :=
  ∀ s : Finset ℕ, s ⊆ Icc 1 H →
  ∀ z g : ℕ → ℂ, (∀ n ∈ s, ‖g n‖ ≤ 1) → Cancellation s g (2*((H:ℝ)/(Real.log H)^B)) →
  ∀ R : ℝ, 0 ≤ R → R ≤ Scale.pw D H → (∀ n ∈ s, z n = g n * R) →
  ∀ f : ℕ → ℂ, Dom W f → ‖∑ n ∈ s, f n * z n‖ ≤ (H:ℝ)/Real.log H

theorem Robust.apply (hw : Robust W) (D : ℝ) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ H in atTop, applicable W D B H := by
  obtain ⟨A,hA⟩ := exists_nat_gt (D+1)
  obtain ⟨B,hB,C,hC,h⟩ := hw A
  refine ⟨B,hB,?_⟩
  filter_upwards [h,robust_absorb hA hC,log_lim.eventually_ge_atTop 1] with H ht hd hl
  intro s hs z g hg hc R hr hr' he f hf
  let v := fun n => if n ∈ s then g n else 0
  have hvg (n) (hn : n ∈ s) : v n = g n := ite_eq_left hn
  have hv (n) : ‖v n‖ ≤ 1 := by
    by_cases hn : n ∈ s
    · rw [hvg _ hn];exact hg _ hn
    · simp [v,hn]
  have hh := ht s hs v hv (Cancellation.on_set hc hvg) f hf
  have eq : (∑ n ∈ s, f n * z n) = (∑ n ∈ s, f n * v n) * R := by
    rw [sum_mul]
    exact sum_congr rfl fun n hn => by rw [he _ hn,hvg _ hn,mul_assoc]
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  exact (mul_le_mul hh hr' hr ((norm_nonneg _).trans hh)).trans hd

end DM
end

-- Partner
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open OGP.Shift (indices shifted)
open OGP.Gain (Column convSum scaled scaled_bd conv_scaled shift_in_range onRange)
open OGP.Gain.Long (Fits signed_cancel)
open DeltaTransfer (Cancellation)

variable {X H i t Bn : ℕ} {D : ℝ} {g β f : ℕ → ℂ} {V : ℕ → ℝ} {Z : Column} {s : Finset ℕ} {l : ℤ}

structure Supply (D : ℝ) (H : ℕ) (β : ℕ → ℂ) : Prop where
  supp : OGP.Gain.Long.supported H β
  bound : ∀ m ∈ Ioc 0 H, ‖β m‖ ≤ pw D H
  conv : ∀ Z : Column, (∀ m, Z.value m ≠ 0 → Rough (root H) m) → ∀ r ∈ Ioc 0 H, ‖convSum Z.value β r‖ ≤ pw D H

lemma Supply.scale_supp (hs : Supply D H β) :
    OGP.Gain.Long.supported H (scaled H (pw D H) β) := by
  intro n hn
  apply hs.supp n
  intro hu
  simp [scaled,onRange,hu] at hn

lemma Supply.scale_bound (hs : Supply D H β) (Z : Column)
    (hz : ∀ m, Z.value m ≠ 0 → Rough (root H) m) (hn : n ∈ Ioc 0 H) :
    ‖convSum Z.value (scaled H (pw D H) β) n‖ ≤ 1 := by
  rw [conv_scaled _ _ _ hn,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pw_pos _ _),div_le_one (pw_pos _ _)]
  exact hs.conv Z hz _ hn

lemma scale_eq (hd : 0 < d) (hD : 0 < D)
    (hz : ∀ n, Z.value n = g n / d) (hn : n ∈ Ioc 0 H) :
    convSum g β n = convSum Z.value (scaled H D β) n * ↑(d*D) := by
  rw [conv_scaled _ _ _ hn,convSum,convSum,Complex.ofReal_mul,sum_div,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [hz]
  have hd' := Complex.ofReal_ne_zero.mpr hd.ne'
  have hD' := Complex.ofReal_ne_zero.mpr hD.ne'
  field_simp

lemma Supply.shift (hs : Supply D H β) (hx : 4*(1+X+l.natAbs) < H)
    (hz : ∀ n, Z.value n = g n / scale d H)
    (hr : ∀ m, Z.value m ≠ 0 → Rough (root H) m)
    (ha : applicable V (d+4+D) Bn H) (hu : s ⊆ indices l X)
    (hc : Cancellation s (shifted (convSum Z.value (scaled H (pw D H) β)) l)
      (2*((H:ℝ)/(Real.log H)^Bn))) (hf : Dom V f) :
    ‖∑ n ∈ s, f n * shifted (convSum g β) l n‖ ≤ (H:ℝ)/Real.log H := by
  have ht : s ⊆ Icc 1 H :=
    hu.trans ((filter_subset _ _).trans (Icc_subset_Icc_right (by omega : X ≤ H)))
  refine ha s ht _ _ (fun n hn => hs.scale_bound Z hr (shift_in_range hx (hu hn))) hc
    (scale d H * pw D H) (mul_nonneg (pw_pos _ _).le (pw_pos _ _).le)
    (pw_add _ _ _).symm.le ?_ f hf
  exact fun n hn => scale_eq (pw_pos _ _) (pw_pos _ _) hz (shift_in_range hx (hu hn))
end Scale

end DM
end
