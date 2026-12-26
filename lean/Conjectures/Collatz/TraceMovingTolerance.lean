import Mathlib
import Conjectures.Collatz.RidgeMoment
import Conjectures.Collatz.TraceDyadicMass

/- Estimate the trace using the drift moment of minimal cycles and a uniform
   absolute bound for signed sampling. The constants in the moment tail
   are chosen after the requested tolerance. -/
namespace MomentWin
open Clock26 Color26 Function Finset Real
noncomputable section

def X (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
def O (d x : ℕ) := (range d).filter fun i => X i x % 2 = 1
def W (d x : ℕ) := (O d x).card
def D (d x : ℕ) : ℝ := (d:ℝ) - Real.log 3 / Real.log 2 * W d x
def Good (x d : ℕ) := 0 < x ∧ 0 < d ∧ X d x = x ∧
  ∀ j, 0 < j → j < d → X j x ≠ x
def Bottom (z : ℕ × ℕ) := Good z.1 z.2 ∧ ∀ i < z.2, z.1 ≤ X i z.1
def datum (U : Finset ℕ) := (if hu : U.Nonempty then U.min' hu else 0,U.card)

lemma iterate_eq (i x : ℕ) : X i x = T^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change T (X i x) = _
    rw [ih,iterate_succ_apply']

lemma bottom {n : ℕ} {U : Finset ℕ} (hu : U ∈ C n) : Bottom (datum U) := by
  have hne := (mem_filter.mp hu).2.1
  let x := U.min' hne
  have hx : x ∈ U := min'_mem _ _
  obtain ⟨he,hv⟩ := cycleData hu hx
  have hd : U.card = minimalPeriod T x := by rw [← he,cycCard]
  have hp : 0 < x := by
    have ht : x ∈ V n := hv 0
    exact lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp ht).1
  rw [datum,dite_eq_left hne]
  change Good x U.card ∧ ∀ i < U.card, x ≤ X i x
  refine ⟨⟨hp,card_pos.mpr hne,?_,?_⟩,?_⟩
  · rw [iterate_eq,hd,iterate_minimalPeriod]
  · intro j hj hl e
    rw [iterate_eq] at e
    have hh : IsPeriodicPt T j x := e
    exact hl.not_ge (hd.trans_le (hh.minimalPeriod_le hj))
  · intro i h
    apply min'_le
    rw [iterate_eq]
    exact closedIter (mem_filter.mp (mem_filter.mp hu).1).2 hx i

lemma datum_inj (n : ℕ) : Set.InjOn datum (C n : Set (Finset ℕ)) := by
  intro U hu V hv eq
  have hmem (A : Finset ℕ) (h : A ∈ C n) : (datum A).1 ∈ A := by
    rw [datum,dite_eq_left (mem_filter.mp h).2.1]
    exact min'_mem A (mem_filter.mp h).2.1
  exact Clock26.unique n hu hv (hmem U hu) (eq.symm ▸ hmem V hv)

lemma xpos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < X i x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    change 0 < T (X i x)
    unfold T
    split <;> omega

lemma logs {x d : ℕ} (hg : Good x d) :
    0 < W d x ∧ (W d x:ℝ)*Real.log 3 < (d:ℝ)*Real.log 2 := by
  have hh : Real.log (X d x:ℝ) - Real.log (x:ℝ) + D d x * Real.log 2 =
      ∑ i ∈ O d x, Real.log (1+1/(3*(X i x:ℝ))) :=
    Conjectures.Collatz.PeakLog x d hg.1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hg.2.2.1,sub_self,zero_add] at hh
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr hg.2.1
  have hw : 0 < W d x := by
    by_contra! hn
    have e : W d x = 0 := by omega
    have he : O d x = ∅ := card_eq_zero.mp e
    rw [D,e,he,sum_empty,Nat.cast_zero,mul_zero,sub_zero] at hh
    exact (mul_pos hd h2).ne' hh
  have hp : 0 < D d x * Real.log 2 := by
    rw [hh]
    refine sum_pos (fun i _ => Real.log_pos ?_) (card_pos.mp hw)
    have hx := xpos hg.1 i
    exact lt_add_of_pos_right _ (by positivity)
  rw [D,sub_mul,mul_right_comm _ (W d x:ℝ), div_mul_cancel₀ _ h2.ne'] at hp
  exact ⟨hw,by linarith⟩

def Sep (a v : ℝ) :=
  ∀ d w : ℕ, 0 < d → 0 < w → (w:ℝ)*Real.log 3 < (d:ℝ)*Real.log 2 →
      a*(w:ℝ)^(-v) ≤ (d:ℝ)*Real.log 2 - (w:ℝ)*Real.log 3

lemma each {x d : ℕ} {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (sep : Sep a v)
    (hg : Good x d) :
    (a/Real.log 2)^(19/20:ℝ) * (d:ℝ)^(-(19*v/20)) ≤ D d x ^ (19/20:ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hw,hl⟩ := logs hg
  have h := sep d _ hg.2.1 hw hl
  have hwd : W d x ≤ d := (card_filter_le _ _).trans_eq (card_range d)
  have h1 : a * (d:ℝ)^(-v) ≤ (d:ℝ)*Real.log 2 - (W d x:ℝ)*Real.log 3 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hw)
      (Nat.cast_le.mpr hwd) (neg_nonpos.mpr hv.le)) ha.le).trans h
  have h2' : a / Real.log 2 * (d:ℝ)^(-v) ≤ D d x := by
    rw [D,div_mul_eq_mul_div,div_mul_eq_mul_div,le_sub_iff_add_le,←add_div,
      div_le_iff₀ h2]
    linarith
  have hp := Real.rpow_le_rpow (by positivity) h2' (show 0 ≤ (19/20:ℝ) by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
      show -v * (19/20:ℝ) = -(19*v/20) by ring] at hp
  exact hp


def mass (s : ℝ) (n : ℕ) : ℝ := ∑ U ∈ C n, (U.card:ℝ)^(-s)

theorem massBound {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (sep : Sep a v) :
    BddAbove (Set.range (mass (19*v/20))) := by
  obtain ⟨B,_,hb⟩ : ∃ B : ℝ, 0 < B ∧ ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, Bottom z) → ∑ z ∈ S, D z.2 z.1^(19/20:ℝ) ≤ B :=
    Conjectures.Collatz.RidgeMoment
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let F := (a/Real.log 2)^(19/20:ℝ)
  have hf : 0 < F := by unfold F; positivity
  refine ⟨B/F,?_⟩
  rintro _ ⟨n,rfl⟩
  have hs := hb ((C n).image datum) (by
    intro z hz
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hz
    exact bottom hu)
  rw [sum_image (datum_inj n)] at hs
  rw [le_div_iff₀ hf,mul_comm,mass,mul_sum]
  exact (sum_le_sum fun U hu => each ha hv sep (bottom hu).1).trans hs

theorem tail {s : ℝ} (hm : BddAbove (Set.range (mass s))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → (∑ U ∈ C n \ C N, (U.card:ℝ)^(-s)) ≤ δ := by
  obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup
    (show (⨆ n, mass s n) - δ < ⨆ n, mass s n by linarith)
  refine ⟨N,fun n hn => ?_⟩
  have hh := le_ciSup hm n
  have he : (∑ U ∈ C n \ C N, (U.card:ℝ)^(-s)) + mass s N = mass s n :=
    sum_sdiff (monoC hn)
  linarith


/- From yubosun123, TraceBulkLimit, commit 7be0acead06a, adapted to
   40 i ≤ N, with 3/4 replacing 501/1000 in the conclusion. -/
private def binK (N r i : ℕ) : ℝ := kr N r i / (Nat.choose N r : ℝ)

private theorem binKZero {N r : ℕ} (h : r ≤ N) : binK N r 0 = 1 := by
  have hp : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos h
  rw [binK, kr0, div_self hp.ne']

private theorem binKRec (N r i : ℕ) (hi : i < N) :
    ((N:ℝ)-i)*binK N r (i+1) = ((N:ℝ)-2*r)*binK N r i - i*binK N r (i-1) := by
  unfold binK
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, krRec N r i hi]

theorem bulkBound (N r i : ℕ) (hn : 0 < N) (hr : N ≤ 4*r ∧ 4*r ≤ 3*N)
    (hi : 40*i ≤ N) :
    |kr N r i / (Nat.choose N r : ℝ)| ≤ (3/4:ℝ)^i := by
  let a : ℝ := 3/4
  have ha : 0 < a := by unfold a; norm_num
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hr1 : (N : ℝ) ≤ 4*r := by exact_mod_cast hr.1
  have hr2 : (4 : ℝ)*r ≤ 3*N := by exact_mod_cast hr.2
  have hc : |(N : ℝ) - 2*r| ≤ N/2 :=
    abs_le.mpr ⟨by linarith only [hr2], by linarith only [hr1]⟩
  change |binK N r i| ≤ a^i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [binKZero (by omega), abs_one, pow_zero]
    | succ j =>
      have hj : j < N := by omega
      have hj' : (j : ℝ) < N := by exact_mod_cast hj
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have hj1 : (40:ℝ)*j ≤ N := by exact_mod_cast (show 40*j ≤ N by omega)
      have cur := ih j (by omega) (by omega)
      have prev : |binK N r (j-1)| ≤ 2 * a^j := by
        refine (ih (j-1) (by omega) (by omega)).trans ?_
        cases j with
        | zero => norm_num
        | succ m =>
          rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by unfold a; norm_num)
      have hscale : (N:ℝ)/2 + 2*j ≤ ((N:ℝ)-j)*a := by
        unfold a
        linarith only [hj0, hj1]
      apply (mul_le_mul_iff_right₀ (sub_pos.mpr hj')).mp
      calc
        _ = |((N:ℝ)-j)*binK N r (j+1)| := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hj')]
        _ ≤ |((N:ℝ)-2*r)*binK N r j| + |j*binK N r (j-1)| := by
          rw [binKRec _ _ _ hj]
          exact abs_sub _ _
        _ ≤ (N:ℝ)/2 * a^j + j*(2*a^j) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hj0]
          exact add_le_add (mul_le_mul hc cur (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left prev hj0)
        _ = ((N:ℝ)/2 + 2*j) * a^j := by ring
        _ ≤ (((N:ℝ)-j)*a) * a^j := mul_le_mul_of_nonneg_right hscale (by positivity)
        _ = _ := by rw [pow_succ', mul_assoc]

lemma flipRec (N r : ℕ) (hr : r ≤ N) (i : ℕ) (hi : i < N) :
    ((N:ℝ)-i)*((-1:ℝ)^(i+1)*kr N r (i+1)) =
      ((N:ℝ)-2*((N-r:ℕ):ℝ))*((-1:ℝ)^i*kr N r i) -
        i*((-1:ℝ)^(i-1)*kr N r (i-1)) := by
  rw [Nat.cast_sub hr,mul_left_comm,krRec _ _ _ hi]
  cases i with
  | zero => norm_num; ring
  | succ j =>
    rw [Nat.add_sub_cancel,pow_succ,pow_succ]
    ring

lemma edge {N m i : ℕ} (hn : 0 < N) (hm : 4*m ≤ N)
    (f : ℕ → ℝ) (hf : 0 < f 0)
    (recF : ∀ j : ℕ, j < N → ((N:ℝ)-j)*f (j+1) = ((N:ℝ)-2*m)*f j - j*f (j-1))
    (hi : 40*i ≤ N) :
    |f i / f 0| ≤ (Real.exp (-((m:ℝ)/N)/2))^i := by
  obtain ⟨hl,hu⟩ := squeeze N m hn hm f hf.le recF _ hi
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h' : 4*(m:ℝ) ≤ N := by exact_mod_cast hm
  have h : (m:ℝ)/N ≤ 1/4 := (div_le_iff₀ hn').mpr (by linarith)
  have hp : 0 ≤ (m:ℝ)/N := by positivity
  have hm' : 0 ≤ 1 - 3*((m:ℝ)/N) := by linarith
  have ha := (mul_nonneg (pow_nonneg hm' i) hf.le).trans hl
  rw [abs_of_nonneg (div_nonneg ha hf.le)]
  exact ((div_le_iff₀ hf).mpr hu).trans
    (pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (-((m:ℝ)/N)/2)]) _)

lemma envelope {N r i : ℕ} (hn : 0 < N) (hr : r ≤ N) (hi : 40*i ≤ N) :
    |kr N r i / (Nat.choose N r:ℝ)| ≤
      (Real.exp (-((min r (N-r) : ℕ):ℝ) / N / 2))^i := by
  have hc : 0 < (Nat.choose N r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  by_cases hl : 4*r ≤ N
  · rw [min_eq_left (by omega : r ≤ N-r), neg_div,←kr0]
    exact edge hn hl (kr N r) (by rwa [kr0]) (krRec N r) hi
  by_cases hu : 4*(N-r) ≤ N
  · have h := edge hn hu (fun j => (-1:ℝ)^j*kr N r j)
      (by simpa only [pow_zero,one_mul,kr0] using hc) (flipRec N r hr) hi
    rw [min_eq_right (by omega : N-r ≤ r), neg_div]
    simpa only [pow_zero,one_mul,kr0,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow] using h
  apply (bulkBound N r i hn (by omega) hi).trans
  have hh : (2:ℝ)*((min r (N-r) : ℕ):ℝ) ≤ N := by
    exact_mod_cast (show 2 * min r (N-r) ≤ N by omega)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hm : ((min r (N-r) : ℕ):ℝ) / N ≤ 1/2 := (div_le_iff₀ hn').mpr (by linarith)
  apply pow_le_pow_left₀ (by norm_num)
  rw [neg_div]
  linarith [Real.add_one_le_exp (-(((min r (N-r) : ℕ):ℝ) / N)/2)]


def propn (n r : ℕ) : ℝ := ((min r (5*n-r) : ℕ):ℝ)/(5*(n:ℝ))

lemma logBound {n r : ℕ} (hn : 2^4096 ≤ n) (hr : r ≤ 5*n) :
    Real.log (1 + freq n r) ≤ Real.log 2 +
      ∑ U ∈ C n, (Real.exp (-(propn n r)/2))^U.card := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^4096) hn
  let z := Real.exp (-(propn n r)/2)
  have hz : 0 < z := Real.exp_pos _
  have hfreq : 0 ≤ freq n r := by unfold freq; positivity
  have hF : freq n r ≤ Z n z := by
    unfold freq Z
    rw [Clock26.enumerate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)),Finset.sum_div]
    refine sum_le_sum ?_
    intro U hU
    have h := envelope (show 0 < 5*n by omega) hr (small hn hU (bias hU))
    rw [Nat.cast_mul,Nat.cast_ofNat,neg_div] at h
    exact (le_abs_self _).trans h
  have h1 := one_le_Z n hz.le
  have hZ : 0 < Z n z := zero_lt_one.trans_le h1
  calc
    _ ≤ Real.log (2*Z n z) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + ∑ U ∈ C n, Real.log (1+z^U.card) := by
      rw [Real.log_mul (by norm_num) hZ.ne',logZ _ hz.le]
    _ ≤ _ := by
      apply add_le_add_right
      refine sum_le_sum (fun U _ => ?_)
      simpa only [add_sub_cancel_left] using
        Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + z^U.card)

lemma damp {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {d : ℕ} (hd : 0 < d) :
    Real.exp (-p/2)^d ≤ (2*s)^s * p^(-s) * (d:ℝ)^(-s) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [←Real.exp_nat_mul,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos hp,
      Real.rpow_def_of_pos hd',←Real.exp_add,←Real.exp_add]
  have h := Real.log_le_sub_one_of_pos (show 0 < p*d/(2*s) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hp.ne' hd'.ne'] at h
  have h' : (Real.log p + Real.log d - Real.log (2*s) + 1)*(2*s) ≤ p*d :=
    (le_div_iff₀ (by positivity)).mp (by linarith)
  exact Real.exp_le_exp.mpr (by linarith)

theorem bound {s : ℝ} (hs : 0 < s) (hm : BddAbove (Set.range (mass s)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ n r : ℕ, 0 < r → r < 5*n →
      Real.log (1+freq n r) ≤ K + ε * (propn n r)^(-s) := by
  let A := (2*s)^s
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨N,hN⟩ := tail hm (ε/A) (div_pos he ha)
  let M := max N (2^4096)
  let samples := ((range M) ×ˢ (range (5*M))).image
    (fun z => Real.log (1 + freq z.1 z.2))
  obtain ⟨b,hb⟩ := samples.bddAbove
  refine ⟨max b (Real.log 2 + (C N).card),?_⟩
  intro n r hr hr'
  have hp : 0 < propn n r := by
    have ht : 0 < min r (5*n-r) := by omega
    have hn : 0 < n := by omega
    unfold propn
    exact div_pos (Nat.cast_pos.mpr ht) (by positivity)
  by_cases hM : n < M
  · have hh : Real.log (1+freq n r) ∈ samples :=
      mem_image.mpr ⟨(n,r),mem_product.mpr ⟨mem_range.mpr hM,mem_range.mpr (by dsimp;omega)⟩,rfl⟩
    exact (hb hh).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  have hn : N ≤ n := (le_max_left _ _).trans (le_of_not_gt hM)
  have hl : 2^4096 ≤ n := (le_max_right _ _).trans (le_of_not_gt hM)
  let p := propn n r
  have hpp : 0 < p := hp
  let z := Real.exp (-p/2)
  have hhead : (∑ U ∈ C N, z^U.card) ≤ (C N).card := by
    have hu : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simpa using (sum_le_sum (s:=C N) (fun U _ =>
      pow_le_one₀ (Real.exp_pos (-p/2)).le hu (n:=U.card)))
  have hrest : (∑ U ∈ C n \ C N, z^U.card) ≤ ε*p^(-s) := by
    calc
      _ ≤ ∑ U ∈ C n \ C N, A*p^(-s)*(U.card:ℝ)^(-s) := by
        refine sum_le_sum fun U hu => damp hpp hs ?_
        exact card_pos.mpr (mem_filter.mp (mem_sdiff.mp hu).1).2.1
      _ = A*p^(-s)*(∑ U ∈ C n \ C N, (U.card:ℝ)^(-s)) := by rw [mul_sum]
      _ ≤ A*p^(-s)*(ε/A) := mul_le_mul_of_nonneg_left (hN _ hn) (by positivity)
      _ = _ := by field_simp
  apply (logBound hl hr'.le).trans
  apply le_trans _ (add_le_add_left (le_max_right _ _) _)
  change Real.log 2 + (∑ U ∈ C n, z^U.card) ≤ Real.log 2 + (C N).card + ε*p^(-s)
  rw [←sum_sdiff (monoC hn)]
  linarith


end
end MomentWin

theorem Conjectures.Collatz.TraceMovingTolerance : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; ∀ a v : ℝ, 0 < a → 0 < v →
    (∀ d w : ℕ, 0 < d → 0 < w →
       (w : ℝ) * Real.log 3 < (d : ℝ) * Real.log 2 →
       a * (w : ℝ) ^ (-v) ≤ (d : ℝ) * Real.log 2 - (w : ℝ) * Real.log 3) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n r : ℕ, 0 < r → r < 5*n →
      let p : ℝ := ((min r (5*n-r) : ℕ) : ℝ) / (5 * (n : ℝ))
      Real.log (1 + (H n r : ℝ) / (B n r : ℝ)) ≤ C + ε * p ^ (-(19*v/20)))) := by
  dsimp only
  intro a v ha hv h ε he
  exact MomentWin.bound (by positivity) (MomentWin.massBound ha hv h) he
