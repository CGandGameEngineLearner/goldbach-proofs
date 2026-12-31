import Conjectures.EdgePublic.FerroCoolingCyclePowerSums.Sectors

/-
The cell bound adapts millerice's FCT.stepA in FerroCycleTiltPartition
(2892d6f7e4, Apache-2.0) to a varying grid.
Relate signed traces to rooted counts and bound the high energy contribution
using a partition into cells. The cooling hypothesis makes the resulting
error smaller than any inverse power of the volume.
-/

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
variable (g b r : Fin (K+1)) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ)
variable (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (hg : n g = 0) (hb : n b = 0)
def splitCnt (i j : ℕ) (c : Fin (K+1)) :=
  if c=g then n r-(i+j) else if c=b then j else if c=r then i else n c

include hgb hgr hbr hg hb in
theorem split_sum {i j : ℕ} (h : i+j ≤ n r) :
    ∑ c, splitCnt g b r n i j c = ∑ c, n c := by
  have he : ∀ c, splitCnt g b r n i j c + (if c=r then n r else 0) =
      n c + (if c=g then n r-(i+j) else 0) + (if c=b then j else 0) + (if c=r then i else 0) := by
    intro c
    by_cases hc : c=g
    · simp [splitCnt,hc,hgb,hgr,hg]
    by_cases hd : c=b
    · simp [splitCnt,hd,hgb.symm,hbr,hb]
    by_cases hr : c=r
    · simp [splitCnt,hr,hgr.symm,hbr.symm,add_comm]
    simp [splitCnt,hc,hd,hr]
  have hs := sum_congr (rfl : (univ : Finset (Fin (K+1)))=univ) fun c _ => he c
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hs
  omega

include hgb hgr hbr hg hb in
theorem edge_split {i j : ℕ} (h : i+j ≤ n r) (w : FCT.Wd X K) :
    edge g b r n i j w ↔ cnt w = splitCnt g b r n i j := by
  have eh : cnt (merge g b r w) g = 0 ∧ cnt (merge g b r w) b = 0 := by
    constructor
    · apply (cnt_zero _ _).mpr
      intro x
      simp only [merge]
      split_ifs with hx
      · exact hgr.symm
      exact fun h' => hx (Or.inl h')
    · apply (cnt_zero _ _).mpr
      intro x
      simp only [merge]
      split_ifs with hx
      · exact hbr.symm
      exact fun h' => hx (Or.inr h')
  constructor
  · rintro ⟨he,hi,hj⟩
    funext c
    by_cases hc : c=g
    · have e := merge_sum g b r hgb hgr hbr w
      rw [he,hi,hj] at e
      simp [splitCnt,hc];omega
    by_cases hd : c=b
    · simp [splitCnt,hd,hgb.symm,hj]
    by_cases hr : c=r
    · simp [splitCnt,hr,hgr.symm,hbr.symm,hi]
    simp only [splitCnt,ite_eq_right hc,ite_eq_right hd,ite_eq_right hr]
    rw [← merge_other g b r hc hd hr w,he]
  · intro he
    refine ⟨?_,by simp [he,splitCnt,hgr.symm,hbr.symm],by simp [he,splitCnt,hgb.symm]⟩
    funext c
    by_cases hc : c=g
    · rw [hc,eh.1,hg]
    by_cases hd : c=b
    · rw [hd,eh.2,hb]
    by_cases hr : c=r
    · rw [hr,merge_sum g b r hgb hgr hbr w,he]
      simp [splitCnt,hgr.symm,hbr.symm,hgb.symm];omega
    rw [merge_other g b r hc hd hr w,he]
    simp [splitCnt,hc,hd,hr]

def expMat (i j : ℕ) := ∑ σ, wt τ β σ * mat σ g b r n i j

def expRoot (j : ℕ) := ∑ σ, wt τ β σ * rooted σ r n j

include hgb hgr hbr hg hb in
theorem expMat_trc {i j : ℕ} (h : i+j ≤ n r) :
    expMat g b r τ β n i j = (-1:ℝ)^(n r-(i+j)) * trc g τ β (splitCnt g b r n i j) := by
  rw [trc_word,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  unfold mat
  congr 1
  have he : (univ.filter fun w : FCT.Wd X K => w ∘ σ = w ∧ edge g b r n i j w) =
      univ.filter (fun w : FCT.Wd X K => w ∘ σ = w ∧ cnt w = splitCnt g b r n i j) :=
    filter_congr fun w _ => and_congr_right fun _ => edge_split _ _ _ _ hgb hgr hbr hg hb h w
  rw [he,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' := (mem_filter.mp hw).2.2
  simp [sgn,hw',splitCnt]

include hgb hgr hbr hg hb in
theorem expMat_rect {i j : ℕ} (hj : 1 ≤ j) (hm : i+j=n r) (hv : n r ≤ Fintype.card X) :
    (∑ a ∈ range (i+1), ∑ t ∈ range j, expMat g b r τ β n a t) = -trc g τ β n ∧
    (∑ t ∈ range j, ((j:ℝ)-t)*expMat g b r τ β n i t) = -expRoot r τ β n j := by
  refine rect_id hj (hm.le.trans hv) ?_ ?_ ?_ ?_
  · intro a t ht
    exact sum_eq_zero fun σ _ => by rw [mat_zero σ _ _ _ hgb hgr hbr n (by omega),mul_zero]
  · intro a
    unfold expMat
    rw [sum_comm,trc_plain _ _ _ _ hg]
    simp only [←mul_sum, row_sum _ _ _ _ hgb hgr hbr n hg hb,hm]
    split_ifs <;> simp
  · intro t ht
    unfold expMat
    rw [sum_comm]
    refine sum_eq_zero fun σ _ => ?_
    rw [← mul_sum,col_sum σ _ _ _ hgr hgb.symm hbr n (by omega),mul_zero]
  · unfold expMat expRoot
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mat_weight σ _ _ _ hgb hgr hbr n hg hb i j hm,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hgb hgr hbr hg hb in
theorem expRoot_err {i j D : ℕ} {E : ℝ}
    (h : Flat g D E (trc g τ β)) (hi : 2*D ≤ i) (hj : 2*D ≤ j)
    (hm : i+j=n r) (hv : n r ≤ Fintype.card X) :
    |expRoot r τ β n j - trc g τ β n| ≤ 2*((Fintype.card X:ℝ)+1)^2 * E := by
  have hd := h.pos
  obtain ⟨hr,hw⟩ := expMat_rect g b r τ β n hgb hgr hbr hg hb (i:=i) (j:=j) (by omega) hm hv
  refine rect_estimate h.err hi hj (hm.le.trans hv) hr hw ?_ ?_
  · intro a t ht
    rw [expMat_trc g b r τ β n hgb hgr hbr hg hb (by omega),abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (h.nn _)]
    apply h.tail
    simp [splitCnt];omega
  intro a t u ha ht hu
  have he : a+(t+u)=a+u+t := by omega
  rw [expMat_trc g b r τ β n hgb hgr hbr hg hb (by omega),
      expMat_trc g b r τ β n hgb hgr hbr hg hb (by omega),he,← mul_sub,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  let m := splitCnt g b r n a (t+u)
  let l := splitCnt g b r n (a+u) t
  have hsum : (∑ c, m c) = ∑ c, l c :=
    (split_sum g b r n hgb hgr hbr hg hb (by omega)).trans
      (split_sum g b r n hgb hgr hbr hg hb (by omega)).symm
  have hghost : m g = l g := by simp [m,l,splitCnt,he]
  have hlarge : ∀ c, m c ≠ l c → D ≤ m c ∧ D ≤ l c := by
    intro c hne
    simp only [m,l,splitCnt,he] at *
    split_ifs at * <;> omega
  have h1 := h.shift m l hsum hghost (fun c hc => (hlarge c hc.ne').2)
  have h2 := h.shift l m hsum.symm hghost.symm (fun c hc => (hlarge c hc.ne).1)
  change |trc g τ β m - trc g τ β l| ≤ E
  rw [abs_le]
  constructor <;> linarith
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable (K L M : ℕ) [NeZero L] [NeZero M]
open FCT FME FSM

theorem cells (hm : 2*M ≤ L) {t : ℝ} (ht : 0 ≤ t)
    (hc : (1 + 3*(K:ℝ)*(L:ℝ)^3) * Real.exp (-(t*(M:ℝ)^2/(18432*(K+1)*(L:ℝ)^2))) ≤ 1/2)
    (m : (Fin 3 → Fin M) → Fin (K+1) → ℕ) :
    trace (Sn (bi L M) m * hk (GW K (be L M)) t) ≤ 2 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hM : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  choose z hz using fun B : Fin 3 → Fin M => Finite.exists_max (m B)
  let η : ℝ := 1/(72*(2*L/M)^2*(2*L/M)^3)
  let v : ℝ := ((L:ℝ)/(2*M))^3/(K+1)
  have hη : 0 < η := by unfold η; positivity
  have hv : 0 < v := by unfold v; positivity
  refine wsum (be L M) (be_sw L M) (bi L M) (be_pres L M) z m
    (be L M) (be_sw L M) (be_pres L M) hv hη.le ?_ ht hz ?_
    (fun j => (1+3*(K:ℝ)*(L:ℝ)^3)^j) ?_ (by norm_num) ?_
  · intro f
    have h := mul_le_mul_of_nonneg_left (cmpK L M f (Ln_card L M hm) (Bk_up L M hm)) hη.le
    have he : η * (36*(2*L/M:ℝ)^2*(2*L/M)^3 * (f ⬝ᵥ (GW K (be L M) *ᵥ f))) =
        1/2*(f ⬝ᵥ (GW K (be L M) *ᵥ f)) := by unfold η; field_simp;ring
    rw [he] at h
    rw [add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul]
    linarith
  · intro x
    have he : v*(K+1) = ((L:ℝ)/(2*M))^3 := by unfold v; field_simp
    rw [he]; exact Bk_lo L M hm (bi L M x)
  · intro j
    have hκ : ∀ x y, hk (G1 (be L M)) (t/2) x y ≤ 1 := by
      intro x y
      exact (single_le_sum (f:=hk (G1 (be L M)) (t/2) x)
        (fun z _ => hk_nonneg _ (gen_off _) (by positivity) _ _) (mem_univ y)).trans_eq
          (hk_row _ (gen_row _) _ _)
    have h := nztr (r:=K) (be L M) (be_sw L M) (bi L M) (be_pres L M) z
      (by positivity) (by norm_num : (0:ℝ)≤1) hκ j
    have he : (Fintype.card (FME.Xt L):ℝ) = (L:ℝ)^3 := by rw [cardT];push_cast;rfl
    simpa only [mul_one,he] using h
  intro N
  have h : ∀ j : ℕ, Real.exp (-(η*t*v)*j)*(1+3*(K:ℝ)*(L:ℝ)^3)^j ≤ (1/2:ℝ)^j := by
    intro j
    have he : η*t*v = t*(M:ℝ)^2/(18432*(K+1)*(L:ℝ)^2) := by unfold η v; field_simp; ring
    rw [mul_comm (-(η*t*v)), Real.exp_nat_mul,← mul_pow, mul_comm,he]
    exact pow_le_pow_left₀ (by positivity) hc _
  exact (sum_le_sum fun j _ => h j).trans ((summable_geometric_two.sum_le_tsum (range N)
    (fun _ _ => by positivity)).trans_eq tsum_geometric_two)

theorem all_cells (hm : 2*M ≤ L) {t : ℝ} (ht : 0 ≤ t)
    (hc : (1+3*(K:ℝ)*(L:ℝ)^3)*Real.exp (-(t*(M:ℝ)^2/(18432*(K+1)*(L:ℝ)^2))) ≤ 1/2) :
    trace (hk (GW K (FSM.tau L)) t) ≤ ((L:ℝ)^3+1)^(M^3*(K+1))*2 := by
  have h : ∀ f : Wd (FME.Xt L) K → ℝ,
      f ⬝ᵥ (GW K (be L M) *ᵥ f) ≤ f ⬝ᵥ (GW K (FSM.tau L) *ᵥ f) := by
    intro f
    rw [GW_quad _ (be_sw L M),GW_quad _ tau_sw]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => Ee_be_le L M f e) (by norm_num)
  refine (tr_cmp0 _ _ (GW_tr _ tau_sw) (GW_tr _ (be_sw L M)) (GW_psd _ tau_sw)
    (GW_psd _ (be_sw L M)) h ht).trans ?_
  have hh := tables (bi L M) (fun _ => (0 : Fin (K+1))) (hk (GW K (be L M)) t)
    (fun _ => hk_nonneg _ (gen_off _) ht _ _) (cells K L M hm ht hc) (L^3)
  have he : ∀ w : Wd (FME.Xt L) K, (nz (bi L M) (fun _ => 0) w).card ≤ L^3 :=
    fun w => (card_le_univ _).trans_eq (cardT L)
  rw [Pc_trace] at hh
  simpa only [trace,Matrix.diag_apply,he,ite_true,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using hh

theorem dom_trace (g : Fin (K+1)) {t : ℝ} (ht : 0 ≤ t) :
    trace (hk (sg g (FSM.tau L)) t) ≤ trace (hk (GW K (FSM.tau L)) t) := by
  change _ ≤ ∑ w, hk (GW K (FSM.tau L)) t w w
  rw [← FCT.tr_rep]
  have hV : (Fintype.card (FSM.Tor L × Fin 3):ℝ) = 3*((L^3:ℕ):ℝ) := by
    rw [Fintype.card_prod,cardT,Fintype.card_fin];push_cast;ring
  have he : -(3:ℝ)*((L^3:ℕ):ℝ)*t/2 = -(Fintype.card (FSM.Tor L × Fin 3):ℝ)*t/2 := by
    rw [hV];ring
  rw [he,←wt_tot]
  simp only [trace,Matrix.diag_apply,sg_heat,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun σ _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left ?_ (wt_pos _ ht _)
  unfold trn
  split_ifs
  · exact (le_abs_self _).trans_eq (phase_abs _ _)
  exact le_rfl
end Cooling
end

noncomputable section
namespace Cooling
open Filter Topology Real
def side (l : ℕ) := (l:ℝ)+3
def vol (l : ℕ) := (l+3)^3
def u (l : ℕ) := ⌊(side l)^((1:ℝ)/4)⌋₊
def D (l : ℕ) := u l ^ 11
def E (l : ℕ) := exp (-(u l:ℝ))

theorem side_lim : Tendsto side atTop atTop :=
  Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
theorem side_pos (l : ℕ) : 0 < side l := by unfold side; positivity
theorem vol_cast (l : ℕ) : (vol l:ℝ) = (side l)^3 := by unfold side vol;push_cast;rfl
theorem vol_lim : Tendsto vol atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (show Tendsto (fun l : ℕ => l+3) atTop atTop from tendsto_atTop_mono (fun l => Nat.le_add_right l 3) tendsto_id)
theorem vol_real : Tendsto (fun l => (vol l:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp vol_lim
theorem u_lim : Tendsto u atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp side_lim)
theorem u_real : Tendsto (fun l => (u l:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp u_lim
theorem D_lim : Tendsto D atTop atTop := (tendsto_pow_atTop (by decide : 11 ≠ 0)).comp u_lim

theorem scale (l : ℕ) (hu : 1 ≤ u l) :
    (u l:ℝ)^4 ≤ side l ∧ side l ≤ 16*(u l:ℝ)^4 := by
  have h := side_pos l
  have he : ((side l)^((1:ℝ)/4))^4 = side l := by
    rw [← Real.rpow_mul_natCast h.le]; norm_num
  have hl : (u l:ℝ) ≤ (side l)^((1:ℝ)/4) := Nat.floor_le (by positivity)
  have hi : (1:ℝ) ≤ u l := by exact_mod_cast hu
  have hq : (side l)^((1:ℝ)/4) ≤ 2*(u l:ℝ) := by
    have : (side l)^((1:ℝ)/4) < (u l:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  exact ⟨(pow_le_pow_left₀ (by positivity) hl 4).trans_eq he,
    he.symm.le.trans ((pow_le_pow_left₀ (by positivity) hq 4).trans_eq (by ring))⟩

theorem D_small : Tendsto (fun l => (D l:ℝ)/vol l) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (tendsto_inv_atTop_zero.comp u_real)
  filter_upwards [u_lim.eventually (eventually_ge_atTop 1)] with l hl
  have hp : (0:ℝ)<u l := by exact_mod_cast (show 0<u l by omega)
  have h := side_pos l
  simp only [Function.comp_apply,D,vol_cast,Nat.cast_pow]
  rw [le_inv_comm₀ (by positivity) hp]
  rw [inv_div,le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf;exact le_rfl) (pow_le_pow_left₀ (by positivity) (scale l hl).1 3)

theorem log_small {a b c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℕ in atTop, a + b * Real.log (u l) ≤ c * (u l:ℝ) := by
  have h1 : Tendsto (fun l => a / (u l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop u_real
  have h2 : Tendsto (fun l => Real.log (u l)/(u l:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp u_real
  have h3 := h1.add (h2.const_mul b)
  simp only [mul_zero,add_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hc),u_real.eventually (eventually_gt_atTop 0)] with l hl hp
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ hp] at hl
  exact hl.le

def Ar (β : ℕ → ℝ) :=
  Tendsto (fun l => (min 1 (β l/side l^2))^(-(11:ℝ)/2)*(log (vol l))^8/vol l)
    atTop (𝓝 0)

theorem ar_lower (β : ℕ → ℝ) (hp : ∀ l, 0 < β l) (har : Ar β) :
    ∀ᶠ l : ℕ in atTop, (u l:ℝ)^5 ≤ β l := by
  unfold Ar at har
  filter_upwards [har.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp vol_real).eventually (eventually_ge_atTop 1),
    u_lim.eventually (eventually_ge_atTop 1)] with l ht hl hu
  let x := min 1 (β l/side l^2)
  have hs := side_pos l
  have hv : (0:ℝ)<vol l := by rw [vol_cast];positivity
  have hβ := hp l
  have hx : 0 < x := by unfold x;positivity
  have he : (x^5)⁻¹ ≤ x^(-(11:ℝ)/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_ge hx (min_le_left _ _) (by norm_num)
  change 1 ≤ Real.log (vol l) at hl
  have h1 : (x^5)⁻¹ ≤ (side l)^3 := by
    rw [← vol_cast]
    refine he.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl (n:=8))).trans ?_)
    simpa using ((div_lt_iff₀ hv).mp ht).le
  have h2 : 1 ≤ (side l)^3 * (β l/side l^2)^5 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at h1
    exact h1.trans (by gcongr; exact min_le_right _ _)
  have h3 : (side l)^3 * (β l/side l^2)^5 = β l ^ 5 / (side l)^7 := by field_simp
  rw [h3,one_le_div (by positivity)] at h2
  have hu' : (1:ℝ) ≤ u l := by exact_mod_cast hu
  refine le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hβ.le ?_
  calc ((u l:ℝ)^5)^5 = (u l:ℝ)^25 := by ring
    _ ≤ (u l:ℝ)^28 := pow_le_pow_right₀ hu' (by decide)
    _ = ((u l:ℝ)^4)^7 := by ring
    _ ≤ (side l)^7 := pow_le_pow_left₀ (by positivity) (scale l hu).1 7
    _ ≤ β l ^ 5 := h2

theorem err_small (k : ℕ) : Tendsto (fun l => (vol l:ℝ)^k * E l) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (12*k)).comp u_real
  have h' := h.const_mul ((4096:ℝ)^k)
  rw [mul_zero] at h'
  refine squeeze_zero' (Eventually.of_forall fun l => mul_nonneg (by positivity) (exp_pos _).le) ?_ h'
  filter_upwards [u_lim.eventually (eventually_ge_atTop 1)] with l hl
  have hs := side_pos l
  simp only [E,Function.comp_apply,vol_cast,←mul_assoc]
  have he := pow_le_pow_left₀ hs.le (scale l hl).2 3
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  exact (pow_le_pow_left₀ (by positivity) he k).trans_eq (by rw [pow_mul];ring)
end Cooling
end

noncomputable section
namespace Cooling
open Filter Topology Real Matrix FDD

theorem cell_size (K : ℕ) (β : ℕ → ℝ) (hp : ∀ l, 0 < β l) (har : Ar β) :
    ∀ᶠ l : ℕ in atTop,
      (1+3*(K:ℝ)*side l^3)*Real.exp (-((β l/2)*((u l:ℝ)^2)^2/(18432*(K+1)*side l^2))) ≤ 1/2 := by
  let c : ℝ := 1/(2*18432*256*(K+1))
  have hc : 0 < c := by unfold c;positivity
  filter_upwards [log_small (a:=log (2*(1+3*(K:ℝ)*4096))) (b:=12) hc,
    ar_lower β hp har,u_lim.eventually (eventually_ge_atTop 1)] with l hx hb hu
  let U := (u l:ℝ)
  have hu' : 1 ≤ U := by unfold U; exact_mod_cast hu
  have hb0 := hp l
  have hs := side_pos l
  have hu0 : 0 < U := by linarith
  have h1 : c*U ≤ ((β l/2)*(U^2)^2/(18432*(K+1)*side l^2)) := by
    calc c*U = (U^5/2)*(U^2)^2/(18432*(K+1)*(16*U^4)^2) := by
            unfold c;field_simp;ring
         _ ≤ _ := by gcongr;exact (scale l hu).2
  have h2 : 2*(1+3*(K:ℝ)*side l^3) ≤ (2*(1+3*(K:ℝ)*4096))* U^12 := by
    have h1 : side l^3 ≤ 4096 * U^12 := (pow_le_pow_left₀ hs.le (scale l hu).2 3).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) K)
    linarith [one_le_pow₀ hu' (n:=12)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul,mul_comm _ 2]
  refine h2.trans ?_
  have h3 : 0 < (2*(1+3*(K:ℝ)*4096))*U^12 := by positivity
  rw [← Real.log_le_log_iff h3 (exp_pos _),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num
  exact hx.trans h1

theorem big_size (K : ℕ) (β : ℕ → ℝ) (hp : ∀ l, 0 < β l) (har : Ar β) :
    ∀ᶠ l : ℕ in atTop,
      exp (-(β l/2)*(1/(side l)^5*(D l:ℝ)^2/4)) *
        ((side l^3+1)^((u l^2)^3*(K+1))*2) ≤ E l := by
  let c : ℝ := 1/(8*(16:ℝ)^5)
  have hc : 0 < c/2 := by unfold c;norm_num
  filter_upwards [log_small (a:=log 2+(K+1)*log 4097) (b:=(K+1)*12) hc,
    ar_lower β hp har,u_lim.eventually (eventually_ge_atTop 1),
    (tendsto_pow_atTop (by decide : 6≠0)).comp u_real |>.eventually
      (eventually_ge_atTop (2/c))] with l hx hb hu hu6
  let U := (u l:ℝ)
  have hu' : 1 ≤ U := by unfold U; exact_mod_cast hu
  have hb0 := hp l
  have hs := side_pos l
  have hu0 : 0 < U := by linarith
  change 2/c ≤ U^6 at hu6
  rw [div_le_iff₀ (show 0<c by unfold c; positivity)] at hu6
  have h1 : c*U^7 ≤ β l/2*(1/(side l)^5*(D l:ℝ)^2/4) := by
    unfold D
    rw [Nat.cast_pow]
    calc c*U^7 = U^5/2*(1/(16*U^4)^5*(U^11)^2/4) := by
            unfold c;field_simp;ring
         _ ≤ _ := by gcongr; exact (scale l hu).2
  have h2 : log (side l^3+1) ≤ log 4097 + 12*log U := by
    have h : side l^3 ≤ 4096 * U^12 :=
      (pow_le_pow_left₀ hs.le (scale l hu).2 3).trans_eq (by ring)
    have h' : side l^3+1 ≤ 4097*U^12 := by linarith [one_le_pow₀ hu' (n:=12)]
    have he := log_le_log (by positivity) h'
    rw [log_mul (by positivity) (by positivity),log_pow] at he
    norm_num at he
    exact he
  have h3 : U^6*(K+1)*log (side l^3+1) + log 2 ≤ (c/2)*U^7 := by
    have hx' : log 2+(K+1)*(log 4097 + 12*log U) ≤ (c/2)*U := by
      dsimp only [U];linarith
    have hlog := mul_le_mul_of_nonneg_right (one_le_pow₀ hu' (n:=6)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ U^6 by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ U^6*(K+1) by positivity)]
  have h4 : U ≤ (c/2)*U^7 := by
    calc U = 2*U/2 := by ring
         _ ≤ U^6*c*U/2 := by gcongr
         _ = (c/2)*U^7 := by ring
  unfold E
  rw [← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,
    log_mul (by positivity) (by positivity),log_pow,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_pow,←pow_mul]
  change -(β l/2)*(1/(side l)^5*(D l:ℝ)^2/4) +
    (U^6*(K+1)*log (side l^3+1)+log 2) ≤ -U
  linarith

theorem eventual_flat (K : ℕ) (g : Fin (K+1)) (β : ℕ → ℝ) (hp : ∀ l, 0 < β l) (har : Ar β) :
    ∀ᶠ l : ℕ in atTop, Flat g (D l) (E l) (trc g (FSM.tau (l+3)) (β l)) := by
  filter_upwards [cell_size K β hp har,big_size K β hp har,large_compare,
    D_lim.eventually (eventually_ge_atTop 2),u_lim.eventually (eventually_ge_atTop 2)]
    with l hsm hbig hc hd hu
  have hs := side_pos l
  have hu1 : 1 ≤ u l := by omega
  have hi : 0 < u l^2 := pow_pos (by omega) _
  haveI : NeZero (u l^2) := ⟨hi.ne'⟩
  have hm : 2*(u l^2) ≤ l+3 := by
    have he : u l ^ 4 ≤ l+3 := by
      have h := (scale l hu1).1
      unfold side at h
      exact_mod_cast h
    refine le_trans ?_ he
    have h2 : 2 ≤ u l^2 := by nlinarith
    rw [show u l^4 = u l^2*u l^2 by ring]
    exact Nat.mul_le_mul_right _ h2
  have hsm' : (1+3*(K:ℝ)*((l+3:ℕ):ℝ)^3) *
      exp (-((β l / 2) * ((u l^2:ℕ):ℝ)^2 / (18432*(K+1)*((l+3:ℕ):ℝ)^2))) ≤ 1/2 := by
    push_cast;exact hsm
  have hβ := hp l
  have h := (dom_trace K (l+3) g (by positivity : 0 ≤ β l / 2)).trans (all_cells K (l+3) (u l^2) hm (by positivity) hsm')
  push_cast at h
  exact flat_of_heat FME.tau_sw hc (by positivity) hβ.le hd (exp_pos _).le
    ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans hbig)
end Cooling
end
