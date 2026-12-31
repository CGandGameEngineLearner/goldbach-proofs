import Conjectures.TriangleLogSaving.Gr05.Defs
import Conjectures.TriangleLogSaving.Gr05.First
import Conjectures.TriangleLogSaving.Gr05.Square

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

def good (N u v : ℕ) : Prop := u ≠ 4*N ∧ v ≠ 4*N ∧ u ≠ v ∧ u+v ≠ 8*N
def total (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) := ∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, if good N u v then f n u v else 0

namespace GainAux

private theorem pBound {N : ℕ} (hn : 23 ≤ N) (x : ℕ) (hx : x ≤ 23*N) :
    |pw x| ≤ 2*level N := by
  unfold pw
  have hp : 0 ≤ level N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  split
  next h =>
    have h1 : (1:ℝ) ≤ x := by exact_mod_cast h.one_le
    rw [abs_of_nonneg (log_nonneg h1)]
    calc
      _ ≤ log ((N:ℝ)^2) := log_le_log (by linarith) (by
        exact_mod_cast (hx.trans ((Nat.mul_le_mul_right N hn).trans_eq (sq N).symm)))
      _ = _ := by rw [log_pow]; norm_num [level]
  next => rw [abs_zero]; positivity

private theorem forced {x : ℕ} (hx : pw x ≠ 0) : x.Prime := by
  by_contra h
  simp [pw,h] at hx

private theorem payBound {N n z u : ℕ} (hn : 23 ≤ N) (ht : n ∈ targ N)
    (hp : pay N n z u ≠ 0) : arm N n z u ∧ |pay N n z u| ≤ (2*level N)^3 := by
  unfold pay at *
  split at hp
  next h =>
    obtain ⟨h1,h2⟩ := h
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨hx,hz⟩ := mul_ne_zero_iff.mp hx
    refine ⟨⟨h1,h2,forced hx,forced hz,forced hy⟩,?_⟩
    rw [ite_eq_left ⟨h1,h2⟩,abs_mul,abs_mul,pow_succ,sq]
    have := (mem_Icc.mp h1).2
    have := (mem_Icc.mp h2).2
    have := (mem_Icc.mp ht).2
    have hl : 0 ≤ level N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    gcongr <;> apply pBound hn <;> omega
  next => exact (hp rfl).elim

private theorem prices {N n : ℕ} (hn : 23 ≤ N) (hl : 2 ≤ level N) (ht : n ∈ targ N)
    (u v : ℕ) :
    prizes N n u v pw * prizes N n u v (rough N) ≤
      ((rows N n u v).card:ℝ)*(score N n u v).card * (2*level N)^13 := by
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlp : 0 < level N := by linarith
  have hy : Y N ≤ N := by
    apply Nat.floor_le_of_le
    rw [← exp_log hp]
    apply exp_le_exp.mpr
    apply (sqrt_le_iff).mpr
    rw [exp_log hp]
    have hle : log (23*N:ℝ) ≤ log ((N:ℝ)^2) := log_le_log (by positivity)
      (by exact_mod_cast (Nat.mul_le_mul_right N hn).trans_eq (sq N).symm)
    rw [log_pow] at hle
    norm_num at hle
    unfold level at hl
    constructor <;> nlinarith
  have hb (w : ℕ → ℝ) (s : Finset ℕ) (D : ℝ) (hd : 0 ≤ D)
      (hw : ∀ z ∈ cent N, w z ≠ 0 → arm N n z u → arm N n z v → z ∈ s ∧ |w z| ≤ D) :
      |prizes N n u v w| ≤ (s.card:ℝ)*(D*(2*level N)^6) := by
    unfold prizes
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ cent N, if z ∈ s then D*(2*level N)^6 else 0 := by
        refine sum_le_sum fun z hz => ?_
        by_cases h : w z * pay N n z u * pay N n z v = 0
        · rw [h, abs_zero]; split <;> positivity
        obtain ⟨hh,hv⟩ := mul_ne_zero_iff.mp h
        obtain ⟨hwz,hu⟩ := mul_ne_zero_iff.mp hh
        obtain ⟨hau,hu'⟩ := payBound hn ht hu
        obtain ⟨hav,hv'⟩ := payBound hn ht hv
        obtain ⟨hs,hD⟩ := hw z hz hwz hau hav
        rw [ite_eq_left hs, abs_mul, abs_mul, show 6=3+3 by rfl,pow_add,← mul_assoc]
        gcongr
      _ ≤ _ := by
        rw [← sum_filter, sum_const,nsmul_eq_mul]
        gcongr
        intro z hz
        exact (mem_filter.mp hz).2
  have hR := hb (rough N) (rows N n u v) 1 zero_le_one (by
    intro z hz hw hu hv
    unfold rough at *
    split at hw
    next h => exact ⟨mem_filter.mpr ⟨hz,hu,hv,h⟩, by simp [h]⟩
    next => contradiction)
  have hP := hb pw (score N n u v) (2*level N) (by positivity) (by
    intro z hz hw hu hv
    have hpr := forced hw
    obtain ⟨h1,h2⟩ := mem_Icc.mp hz
    have hc : clean N z := by
      intro p hp' hd
      obtain ⟨hpy,hpp⟩ := Nat.mem_primesLE.mp hp'
      rcases (Nat.dvd_prime hpr).mp hd with h|h
      · exact hpp.ne_one h
      · omega
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hu,hv,hc⟩,hpr⟩,pBound hn _ (by omega)⟩)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  convert mul_le_mul hP hR (abs_nonneg _) (by positivity) using 1
  ring

private theorem bad (N : ℕ) :
    (∑ u ∈ off N, ∑ v ∈ off N, if good N u v then (0:ℝ) else 1) ≤
      4*(off N).card := by
  let s := off N
  have h (i : ℕ) : (∑ j ∈ s, if j = i then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> norm_num
  calc
    _ ≤ ∑ u ∈ s, ∑ v ∈ s, ((if u=4*N then (1:ℝ) else 0) +
        (if v=4*N then 1 else 0) + (if v=u then 1 else 0) +
        (if v=8*N-u then 1 else 0)) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      unfold good
      split_ifs <;> first | norm_num1; done | exfalso; omega
    _ ≤ ∑ u ∈ s, ((s.card:ℝ)*(if u=4*N then 1 else 0) + 1 + 1 + 1) := by
      refine sum_le_sum fun u _ => ?_
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (add_le_add (add_le_add le_rfl (h _)) (h _)) (h _)
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      change _ ≤ 4*(s.card:ℝ)
      linarith [mul_le_mul_of_nonneg_left (h (4*N)) (Nat.cast_nonneg (α := ℝ) s.card)]

private theorem aggregate {N : ℕ} (hn : 23 ≤ N) (hl : 2 ≤ level N)
    (hs : ∀ n ∈ targ N,
      (∑ u ∈ off N, ∑ v ∈ off N, cash N * (prizes N n u v (rough N))^2) ≤
      (∑ u ∈ off N, ∑ v ∈ off N, prizes N n u v pw * prizes N n u v (rough N)) +
        (N:ℝ)^4/(level N)^7) :
    cash N * (∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, (prizes N n u v (rough N))^2) ≤
    total N (fun n u v => ((rows N n u v).card:ℝ)*(score N n u v).card) * (2*level N)^13 +
    (targ N).card * ((4*(off N).card : ℝ)*((cent N).card*(cent N).card*(2*level N)^13) +
      (N:ℝ)^4/(level N)^7) := by
  have hlp : 0 < level N := by linarith
  let d : ℝ := (cent N).card*(cent N).card*(2*level N)^13
  unfold total
  rw [← nsmul_eq_mul, ← sum_const, sum_mul, ← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n ht => ?_
  simp only [mul_sum]
  refine (hs n ht).trans ?_
  rw [← add_assoc]
  apply add_le_add_left
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (bad N)
    (show 0 ≤ d by unfold d; positivity)))
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine (prices hn hl ht u v).trans ?_
  split
  · simp
  · simp only [zero_mul,zero_add,one_mul]
    have h1 : rows N n u v ⊆ cent N := filter_subset _ _
    have h2 : score N n u v ⊆ cent N := (filter_subset _ _).trans h1
    gcongr

private theorem cardT {N : ℕ} (hn : 23 ≤ N) : ((targ N).card:ℝ) ≤ 2*N := by
  exact_mod_cast (show (targ N).card ≤ 2*N by rw [targ,Nat.card_Icc]; omega)

private theorem cardO {N : ℕ} (hn : 23 ≤ N) : ((off N).card:ℝ) ≤ 9*N := by
  exact_mod_cast (show (off N).card ≤ 9*N by rw [off,Nat.card_Icc]; omega)

private theorem cs {N : ℕ} (hn : 23 ≤ N) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, f n u v)^2 ≤
      162*(N:ℝ)^3 * (∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, (f n u v)^2) := by
  let s := targ N ×ˢ (off N ×ˢ off N)
  let g : ℕ × ℕ × ℕ → ℝ := fun p => f p.1 p.2.1 p.2.2
  have h : (s.card:ℝ) ≤ 162*(N:ℝ)^3 := by
    simp only [s,card_product,Nat.cast_mul]
    convert mul_le_mul (cardT hn) (mul_le_mul (cardO hn) (cardO hn) (by positivity)
      (by positivity)) (by positivity) (by positivity) using 1
    ring
  have hcs : (∑ i ∈ s, g i)^2 ≤ s.card * ∑ i ∈ s, (g i)^2 := sq_sum_le_card_mul_sum_sq
  have hh := hcs.trans
    (mul_le_mul_of_nonneg_right h (sum_nonneg fun i _ => sq_nonneg (g i)))
  simpa only [s,g,sum_product] using hh

private theorem mainTerm {a b X R C S Q : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : 0<X) (hr : 0<R) (hq : 0 ≤ Q)
    (hc : a*R ≤ C) (hf : b*X^4 ≤ S*R) (hs : S^2 ≤ 162*X^3*Q) :
    (a*b^2/162)*X^5 ≤ C*Q*R := by
  apply le_of_mul_le_mul_left _ (show 0 < 162*X^3 by positivity)
  calc
    _ = a*(b*X^4)^2 := by ring
    _ ≤ a*(S*R)^2 := by gcongr
    _ = a*S^2*R^2 := by ring
    _ ≤ a*(162*X^3*Q)*R^2 := by gcongr
    _ = 162*X^3*(a*R*Q*R) := by ring
    _ ≤ _ := by gcongr

private theorem tiny (d : ℝ) (hd : 0<d) : ∀ᶠ N : ℕ in atTop,
    648*(2:ℝ)^13*(level N)^14 ≤ d*N ∧ 2 ≤ d*(level N)^6 := by
  have ht := ((isLittleO_log_rpow_rpow_atTop (14:ℕ) (by norm_num : (0:ℝ)<1)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < d/(648*2^13) by positivity)
  have ht' : Tendsto (fun N : ℕ => (level N)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht, ht'.eventually (eventually_ge_atTop (2/d))] with N h h'
  constructor
  · change ‖(level N)^((14:ℕ):ℝ)‖ ≤ d/(648*2^13)*‖(N:ℝ)^(1:ℝ)‖ at h
    rw [rpow_natCast,rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg
      (by positivity)] at h
    linarith
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp h'

private theorem err {N : ℕ} (hn : 23 ≤ N) (hl : 2 ≤ level N) {d : ℝ}
    (h : 648*(2:ℝ)^13*(level N)^14 ≤ d*N ∧ 2 ≤ d*(level N)^6) :
    (targ N).card * ((4*(off N).card : ℝ)*((cent N).card*(cent N).card*(2*level N)^13) +
      (N:ℝ)^4/(level N)^7) * root N ≤ 2*d*(N:ℝ)^5 := by
  have hlp : 0 < level N := by linarith
  have hroot : root N ≤ level N := by
    apply (sqrt_le_iff).mpr
    constructor <;> nlinarith
  have hc : ((cent N).card:ℝ) ≤ 3*N := by
    exact_mod_cast (show (cent N).card ≤ 3*N by rw [cent,Nat.card_Icc]; omega)
  have ht := cardT hn
  have ho := cardO hn
  calc
    _ ≤ 2*(N:ℝ) * (4*(9*N)*(3*N*(3*N)*(2*level N)^13) +
        (N:ℝ)^4/(level N)^7) * level N := by
      have hr : 0 ≤ root N := sqrt_nonneg _
      gcongr
    _ = 648*2^13*(level N)^14*(N:ℝ)^4 + 2/(level N)^6*(N:ℝ)^5 := by
      field_simp
      ring
    _ ≤ d*N*(N:ℝ)^4 + d*(N:ℝ)^5 := by
      have h' := (div_le_iff₀ (show 0 < (level N)^6 by positivity)).mpr h.2
      exact add_le_add (mul_le_mul_of_nonneg_right h.1 (by positivity))
        (mul_le_mul_of_nonneg_right h' (by positivity))
    _ = _ := by ring

end GainAux
open GainAux

theorem gain (a : ℝ) (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Uniform N → a * root N ≤ cash N → a * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N →
  c*(N:ℝ)^5 ≤ total N (fun n u v => ((rows N n u v).card:ℝ)*(score N n u v).card) * (level N)^13 * root N := by
  obtain ⟨b,hb,hfirst⟩ := first a ha
  let d := a*b^2/162/4
  have hd : 0 < d := by unfold d; positivity
  refine ⟨2*d/2^13,by positivity,?_⟩
  filter_upwards [hfirst,square,tiny d hd,eventually_ge_atTop 23,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with N hf hs he hn hl
  intro hu hc hz
  change 2 ≤ level N at hl
  have hr : 0 < root N := sqrt_pos.mpr (by linarith)
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have h := mainTerm ha hb hx hr (by positivity) hc (hf hz)
    (cs hn (fun n u v => prizes N n u v (rough N)))
  have hupp := mul_le_mul_of_nonneg_right (aggregate hn hl (hs hu)) hr.le
  rw [add_mul] at hupp
  have hh := (h.trans hupp).trans (add_le_add le_rfl (err hn hl he))
  unfold d at *
  linarith only [hh]

end Crown
