import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.FractionalObstruction

-- RadicalDigits

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

variable {ι : Type} (v : FinitePlace K)
lemma digits {x : ι → K} (hx : ∀ i, v (x i) ≤ 1) :
    ∃ f : ι → Fin (normQ v), ∀ i j, f i = f j →
      v (x i - x j) ≤ exp (-log (normQ v)) := by
  let U := {i // v (x i) = 1}
  obtain ⟨g,hg⟩ := unit_residues v (x := fun i : U ↦ x i) (fun i ↦ i.property)
  have hq := normQ_gt v
  let f (i : ι) : Fin (normQ v) := if h : v (x i) = 1 then
    ⟨(g ⟨i,h⟩).val + 1,by have := (g ⟨i,h⟩).isLt; omega⟩ else ⟨0,by omega⟩
  refine ⟨f,fun i j he ↦ ?_⟩
  have hh : v (x i - x j) < 1 := by
    replace he := congrArg Fin.val he
    unfold f at he
    split at he <;> split at he
    · rename_i hi hj
      have h := hg ⟨i,hi⟩ ⟨j,hj⟩ (Fin.ext (Nat.succ.inj he))
      rw [one_sub_div (FinitePlace.pos_iff.mp (hj.symm ▸ zero_lt_one)),map_div₀,hj,div_one,swap_sub] at h
      exact h
    · exact False.elim (Nat.succ_ne_zero _ he)
    · exact False.elim (Nat.succ_ne_zero _ he.symm)
    · rename_i hi hj
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans_lt (max_lt ((hx i).lt_of_ne hi) ?_)
      rw [v_neg]
      exact (hx j).lt_of_ne hj
  by_cases hz : x i - x j = 0
  · rw [hz,map_zero]; positivity
  rw [← log_le_iff_le_exp (FinitePlace.pos_iff.mpr hz)]
  linarith only [discrete v hz hh]

theorem classes (a : ℕ) {x : ι → K} (hx : ∀ i, v (x i) ≤ 1) :
    ∃ f : ι → Fin (normQ v ^ a), ∀ i j, f i = f j →
      v (x i - x j) ≤ exp (-(a * log (normQ v))) := by
  induction a generalizing x with
  | zero =>
    refine ⟨fun _ ↦ ⟨0,by simp⟩,fun i j _ ↦ ?_⟩
    rw [Nat.cast_zero,zero_mul,neg_zero,exp_zero,sub_eq_add_neg]
    exact (FinitePlace.add_le v _ _).trans (max_le (hx i) (by rw [v_neg]; exact hx j))
  | succ a ih =>
    obtain ⟨g,hg⟩ := digits v hx
    by_cases hi : Nonempty ι
    swap
    · have := not_nonempty_iff.mp hi
      exact ⟨isEmptyElim,fun i ↦ isEmptyElim i⟩
    let b (i) := Function.invFun g (g i)
    let y i := (x i - x (b i)) / uniformizer v
    have hv : v (uniformizer v) = exp (-log (normQ v)) := by
      rw [uniformizer_val,exp_neg,exp_log (by have := normQ_gt v; positivity)]
      simp
    have hy (i) : v (y i) ≤ 1 := by
      unfold y
      rw [map_div₀,hv,div_le_one (exp_pos _)]
      exact hg _ _ (Function.invFun_eq ⟨i,rfl⟩).symm
    obtain ⟨f,hf⟩ := ih hy
    let e := Fintype.equivFinOfCardEq (α := Fin (normQ v ^ a) × Fin (normQ v))
      (show _ = normQ v ^ (a+1) by simp [pow_succ])
    refine ⟨fun i ↦ e (f i,g i),fun i j he ↦ ?_⟩
    obtain ⟨h1,h2⟩ := Prod.mk.inj (e.injective he)
    have hb : b i = b j := by
      unfold b
      rw [h2]
    have hh := hf _ _ h1
    unfold y at hh
    rw [hb,← sub_div,sub_sub_sub_cancel_right,map_div₀,hv,div_le_iff₀ (exp_pos _),← exp_add] at hh
    refine hh.trans_eq ?_
    rw [Nat.cast_succ]; congr 1; ring

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalRadius

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

def reserve (r a : ℕ) := if r = 0 then (a:ℝ)-1/2 else (a:ℝ)

lemma strong_radius (D : Depth v p r) (hr : 2 * Module.finrank ℚ K < p^r*(p-1))
    {x : K} (hx : v x = 1) {a : ℕ} (ha : 1 ≤ a)
    (hh : v (1-x) ≤ exp (-(a*log (normQ v)))) :
    v (1-x^liftExp v p r) ≤ exp (-(loss v p + reserve r a*log (normQ v))) := by
  let y := x^(normQ v-1)
  have hy : v (1-y)<1 := pow_residue v hx
  have hy' : v (1-y) ≤ exp (-(a*log (normQ v))) := (close_nat v hx _).trans hh
  rw [liftExp,pow_mul]
  change v (1-y^(p^r)) ≤ _
  by_cases hz : 1-y^(p^r) = 0
  · rw [hz,map_zero]; positivity
  have hpos : 0 < v (1-y^(p^r)) := FinitePlace.pos_iff.mpr hz
  have hq := logQ_pos v
  have hp := D.prime.pos
  have hy0 : 1-y ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,one_pow,sub_self] at hz
    exact hz rfl
  have hm : loss v p ≤ -log (v (p:K)) :=
    div_le_self (neg_nonneg.mpr (log_nonpos D.pos.le D.small.le))
      (Nat.one_le_cast.mpr (Nat.sub_pos_of_lt D.prime.one_lt))
  suffices hv : v (1-y^(p^r)) ≤ v (1-y)^(p^r) ∨
      v (1-y^(p^r)) ≤ v (1-y)*v (p:K) by
    rw [← log_le_iff_le_exp hpos]
    have h1 := (log_le_iff_le_exp (FinitePlace.pos_iff.mpr hy0)).mpr hy'
    rcases hv with h|h
    · have hf := log_le_log hpos h
      rw [log_pow] at hf
      have hl : loss v p ≤ (↑(p^r:ℕ):ℝ) * log (normQ v)/2 := by
        rw [loss,div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt D.prime.one_lt)]
        have h2 := mul_le_mul_of_nonneg_left (log_le_log (by positivity : 0 < (p:ℝ))
          (Nat.cast_le.mpr D.le)) (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
        have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr.le) hq.le
        rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h3
        linarith only [h2,h3,nat_local v D.prime.ne_zero]
      have h3 : (1:ℝ) ≤ (↑(p^r:ℕ):ℝ) := Nat.one_le_cast.mpr (pow_pos hp r)
      have ha' : (1:ℝ) ≤ a := Nat.one_le_cast.mpr ha
      have ht : reserve r a*log (normQ v) ≤ (↑(p^r:ℕ):ℝ) * ((a:ℝ)-1/2)*log (normQ v) := by
        apply mul_le_mul_of_nonneg_right _ hq.le
        rw [reserve]
        split
        · exact le_mul_of_one_le_left (by linarith) h3
        next hh =>
          have ht : (2:ℝ) ≤ (↑(p^r:ℕ):ℝ) := by
            exact_mod_cast D.prime.two_le.trans (Nat.le_self_pow hh _)
          nlinarith
      linarith only [hf,hl,ht,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (p^r) (α := ℝ))]
    · have hf := log_le_log hpos h
      rw [log_mul (FinitePlace.pos_iff.mpr hy0).ne' D.pos.ne'] at hf
      have ht : reserve r a ≤ a := by unfold reserve; split <;> linarith
      linarith only [hf,h1,hm,mul_le_mul_of_nonneg_right ht hq.le]
  cases r with
  | zero => left; simp
  | succ k =>
    have h := power_progress v D.prime D.small hy k
    rw [pow_succ,pow_mul]
    rcases lt_or_ge (v (1-y^(p^k))^(p-1)) (v (p:K)) with hb|hb
    · right
      rw [(prime_step v D.prime h.1).1 hb]
      exact mul_le_mul_of_nonneg_right (close_nat v (unit_of_close v hy) _) D.pos.le
    left
    rw [pow_mul]
    exact ((prime_step v D.prime h.1).2 hb).trans
      (pow_le_pow_left₀ (apply_nonneg _ _) (h.2.resolve_left (not_lt.mpr hb)) _)

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalSlice

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)


theorem slice (h : UnitInput v s u t B δ p r) (hJ : 0 < J)
    {t' : ℕ} (ht : 1 ≤ t')
    (hc : (J-1)*normQ v^t' < ∏ i, (L i + 1)) (hF : 1 ≤ F) (hL : ∀ i, (L i:ℝ) ≤ F) :
    ∃ Q : Frame s v u p r J L F,
      ∀ i, ‖Q.freq i‖ ≤ exp (-(loss v p + reserve r t'*log (normQ v))) := by
  let S := Fintype.piFinset fun i ↦ range (L i + 1)
  let x (b : ↥S) := ∏ i, u i ^ b.val i
  have hx (b) : v (x b) = 1 := by simp [x,map_prod,map_pow,h.unit]
  have hq := normQ_gt v
  have : Nonempty (Fin (normQ v^t')) := ⟨⟨0,by positivity⟩⟩
  obtain ⟨f,hf⟩ := classes v t' (fun b ↦ (hx b).le)
  obtain ⟨g,hg,hg'⟩ := common_fiber f (J := J) (by
    simpa [S,Fintype.card_piFinset] using hc)
  let z : Fin J := ⟨0,hJ⟩
  let a (b) := (g b).val
  let o := a z
  have ha : Function.Injective a := Subtype.val_injective.comp hg
  have haL (b i) : a b i ≤ L i :=
    Nat.le_of_lt_succ (mem_range.mp ((Fintype.mem_piFinset.mp (g b).property) i))
  have ho := haL z
  have hh (i) : v (1-∏ k, u k ^ diff a o i k) ≤ exp (-(t'*log (normQ v))) := by
    have he : ∏ k, u k ^ diff a o i k = x (g i) / x (g z) := by
      simp only [diff,zpow_sub₀ (h.nonzero _),zpow_natCast,prod_div_distrib]; rfl
    rw [he,one_sub_div (FinitePlace.pos_iff.mp (by rw [hx]; exact one_pos)),map_div₀,hx,div_one]
    exact hf _ _ (hg' z i)
  have hv (i) : v (1-∏ k, u k ^ diff a o i k) < 1 :=
    (hh i).trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr ht) (logQ_pos v))))
  obtain ⟨R,hR,h0,he⟩ := local_tower (a := a) (o := o) h.config h.norm h.margin h.nonzero hv
  obtain ⟨A,hA,hd,hμ⟩ := prepare K (Kv v) (radix_choice p)
  have hp := prime p
  obtain ⟨e,hb,he'⟩ := logarithmic_steps (volume_ge h) hp
  obtain ⟨l,hl,hl'⟩ := logarithmic_steps hF hp
  have hlo : l ≠ 0 := by intro hx; rw [hx,pow_zero] at hl; exact hl.not_ge hF
  have hl'': ∀ i k, a i k < (radix p)^l := fun i k ↦ by
    exact_mod_cast ((Nat.cast_le.mpr (haL i k)).trans (hL k)).trans_lt hl
  suffices hw : ∃ Q : Frame s v u p r J L F, Q.a = a ∧ Q.o = o by
    obtain ⟨Q,ha',ho'⟩ := hw
    refine ⟨Q,fun i ↦ ?_⟩
    rw [freq,ha',ho',frequency_rescale,norm_div,h.denom,div_one]
    change ‖form v p r u (diff a o i)‖ ≤ _
    have hu : v (∏ k, u k ^ diff a o i k) = 1 := by simp [map_prod,map_zpow₀,h.unit]
    rw [form_norm v h.config h.nonzero hu]
    exact strong_radius h.config h.margin hu ht (hh i)
  refine ⟨⟨a,o,ha,haL,ho,hv,A,hA,hd,hμ,R,hR,h0,l+e-1,?_,?_⟩,rfl,rfl⟩
  · rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel (by omega : 1 ≤ l+e),
      Nat.cast_add]
    linarith only [he',hl']
  intro j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l+e)]
  exact R.isolate A hd (by have := h.size; omega : 2 ≤ s) (normQ_gt v) hp
    (coprime_pow h.config.prime r) h.nonzero h.indep hb.le ha hl'' j (he j)

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalPath

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

namespace Path
variable {s p S A : ℕ}
def base (p S l : ℕ) := min (radix p ^ l) (S+1)
def nodes (p s S A i : ℕ) := A * base p S (i/s) * radix p ^ (i % s)

lemma pos (p S l : ℕ) : 0 < base p S l :=
  lt_min (pow_pos (prime p).pos _) (by omega)

lemma base_zero (p S : ℕ) : base p S 0 = 1 := by simp [base]

lemma le (p S l : ℕ) : base p S l ≤ radix p^l := min_le_left _ _
lemma cap (p S l : ℕ) : base p S l ≤ S+1 := min_le_right _ _

lemma succ (p S l : ℕ) : base p S (l+1) ≤ base p S l * radix p := by
  rw [base,base,pow_succ,← min_mul_mul_right] <;> first | exact Nat.zero_le _ | skip
  exact min_le_min le_rfl (Nat.le_mul_of_pos_right _ (prime p).pos)

lemma nodes_pos (p s S : ℕ) (hA : 0 < A) (i : ℕ) : 0 < nodes p s S A i :=
  Nat.mul_pos (Nat.mul_pos hA (pos ..)) (pow_pos (prime p).pos _)

lemma nodes_zero (p s S A : ℕ) : nodes p s S A 0 = A := by simp [nodes,base_zero]

lemma nodes_end (p S A : ℕ) (hs : 0 < s) :
    nodes p s S A (s*S) = A * base p S S := by simp [nodes,Nat.mul_div_cancel_left _ hs]

lemma decode (p S A l : ℕ) {j : ℕ} (hj : j < s) :
    nodes p s S A (s*l+j) = A * base p S l * radix p^j := by
  rw [nodes,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

lemma nodes_le (p S A i : ℕ) (hs : 0 < s) :
    nodes p s S A i ≤ A * (S+1) * radix p^(s-1) := by
  unfold nodes
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cap ..)) (Nat.pow_le_pow_right (prime p).pos
    (Nat.le_sub_one_of_lt (Nat.mod_lt i hs)))

lemma within (p S A i : ℕ) (hs : 0 < s) (hj : i % s < s-1) :
    (i+1)/s = i/s ∧ nodes p s S A (i+1) = nodes p s S A i * radix p := by
  have he : i+1 = s*(i/s)+(i % s+1) := by have := Nat.div_add_mod i s; omega
  rw [he,Nat.mul_add_div hs,Nat.div_eq_of_lt (by omega : i % s+1 < s),add_zero,decode _ _ _ _ (by omega)]
  simp [nodes,pow_succ,mul_assoc]

lemma change_level (p S A i : ℕ) (hs : 0 < s) (hj : i % s = s-1) :
    (i+1)/s = i/s+1 ∧ nodes p s S A (i+1) = A * base p S (i/s+1) := by
  have he : i+1 = s*(i/s+1) := by rw [Nat.mul_succ]; have := Nat.div_add_mod i s; omega
  simp [he,nodes,Nat.mul_div_cancel_left _ hs]

lemma idx (p l N i : ℕ) (hi : i < N) :
    index p l i < (if l = 0 then 1 else radix p)*N := by
  unfold index
  split
  · simpa using hi
  have hh := Nat.mul_le_mul_left (radix p) (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at hh
  have := (prime p).two_le
  omega
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalSum

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {S A X Y i j l : ℕ} {M W ρ : ℝ}

def degBase (p : ℕ) : ℝ := ↑(radix p - 1 : ℕ)
def bonus (p l : ℕ) : ℝ := if l = 0 then 1 else radix p

lemma two (p : ℕ) : (2:ℝ) ≤ radix p := by exact_mod_cast (prime p).two_le
lemma three (p : ℕ) : (radix p:ℝ) ≤ 3 := by
  rcases radix_choice p with h|h <;> rw [h] <;> norm_num

lemma b_eq (p : ℕ) : degBase p = (radix p:ℝ)-1 := by
  rw [degBase,Nat.cast_sub (prime p).pos,Nat.cast_one]

lemma bpos (p : ℕ) : 0 < degBase p := by rw [b_eq]; linarith [two p]
lemma bp (p : ℕ) : degBase p * radix p ≤ 6 := by rw [b_eq]; nlinarith [two p,three p]
lemma bonus_le (p l : ℕ) : bonus p l ≤ radix p := by
  unfold bonus; split <;> linarith [two p]

lemma geometric (p S : ℕ) :
    degBase p * (∑ i ∈ range S, 1 / (radix p:ℝ)^i) ≤ radix p := by
  have ht := (prime p).pos
  have he : degBase p * (∑ i ∈ range S, 1 / (radix p:ℝ)^i) =
      (radix p:ℝ) * (1 - 1/(radix p:ℝ)^S) := by
    induction S with
    | zero => simp
    | succ S ih =>
      rw [sum_range_succ,mul_add,ih,b_eq,pow_succ]
      field_simp
      ring
  rw [he]
  exact mul_le_of_le_one_right (by positivity) (by simp)

lemma geom_two (p S : ℕ) : ∑ i ∈ range S, 1 / (radix p:ℝ)^i ≤ 2 := by
  apply le_of_mul_le_mul_left _ (bpos p)
  exact (geometric p S).trans (by rw [b_eq]; linarith [two p])

lemma base_sum (p S : ℕ) : ∑ l ∈ range S, 1 / (base p S l:ℝ) ≤ 3 := by
  have h (l : ℕ) : 1 / (base p S l:ℝ) ≤ 1 / (radix p:ℝ)^l + 1 / (S+1:ℝ) := by
    unfold base
    have := (prime p).pos
    rcases le_total (radix p^l) (S+1) with h|h
    · rw [min_eq_left h,Nat.cast_pow]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h,Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum (fun l _ ↦ h l)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  linarith only [geom_two p S,show (S:ℝ)/(S+1) ≤ 1 by rw [div_le_one (by positivity)]; linarith]

lemma bonus_sum (p S : ℕ) :
    degBase p * (∑ l ∈ range S, bonus p l / (radix p:ℝ)^l) ≤ 5 := by
  have := (prime p).pos
  cases S with
  | zero => simp
  | succ S =>
    rw [sum_range_succ']
    have he (i : ℕ) : bonus p (i+1) / (radix p:ℝ)^(i+1) = 1 / (radix p:ℝ)^i := by
      rw [bonus,ite_eq_right (Nat.succ_ne_zero _),pow_succ]
      field_simp
    rw [sum_congr rfl (fun i _ ↦ he i),pow_zero,div_one,show bonus p 0 = 1 by simp [bonus],
      mul_add,mul_one]
    exact (add_le_add_left (geometric p S) _).trans (by rw [b_eq]; linarith [three p])

def fee (p s S : ℕ) (M W : ℝ) (l j : ℕ) :=
  if j = s-1 then M / base p S l + degBase p * radix p * W / (radix p:ℝ)^l
  else M / base p S l / (radix p:ℝ)^j +
    degBase p * radix p * W * bonus p l / (radix p:ℝ)^l

lemma level_sum (p S l : ℕ) (hs : 1 ≤ s) (hm : 0 ≤ M) (W : ℝ) :
    ∑ j ∈ range s, fee p s S M W l j ≤ 3*M*(1/base p S l) +
      degBase p * radix p * W * ((↑(s-1:ℕ):ℝ) * (bonus p l/(radix p:ℝ)^l) + 1/(radix p:ℝ)^l) := by
  obtain ⟨n,rfl⟩ : ∃ n, s = n+1 := ⟨s-1,by omega⟩
  rw [sum_range_succ]
  simp only [fee,Nat.add_sub_cancel,ite_true]
  rw [sum_congr rfl (fun i hi ↦ ite_eq_right (mem_range.mp hi).ne),sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul]
  simp_rw [div_eq_mul_one_div (M / base p S l)]
  rw [← mul_sum]
  have hhh := mul_le_mul_of_nonneg_left (geom_two p n)
    (show 0 ≤ M / base p S l by positivity)
  simp only [div_eq_mul_inv] at hhh ⊢
  linarith only [hhh]
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalTotal

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {S A X Y i j l : ℕ} {M W ρ : ℝ}

def bill (p s S : ℕ) (M W : ℝ) (i : ℕ) :=
  if i = s*S then (M + 6*W) / base p S S else fee p s S M W (i/s) (i % s)

lemma fees (p S : ℕ) (hs : 1 ≤ s) (hm : 0 ≤ M) (hw : 0 ≤ W) :
    ∑ i ∈ range (s*S), bill p s S M W i ≤ 9*M + (15*s-6)*W := by
  rw [Matveev.sum_range_mul_eq]
  have he (l : ℕ) (hl : l ∈ range S) :
      ∑ j ∈ range s, bill p s S M W (s*l+j) ≤ 3*M*(1/base p S l) +
        degBase p * radix p * W *
          ((↑(s-1:ℕ):ℝ) * (bonus p l/(radix p:ℝ)^l) + 1/(radix p:ℝ)^l) := by
    refine Eq.trans_le (sum_congr rfl fun j hj ↦ ?_) (level_sum p S l hs hm W)
    have h1 := mem_range.mp hj
    have h2 := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (mem_range.mp hl))
    rw [Nat.mul_succ] at h2
    rw [bill,ite_eq_right (by omega : s*l+j ≠ s*S),Nat.mul_add_div hs,
      Nat.div_eq_of_lt h1,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt h1]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum]
  have ha := mul_le_mul_of_nonneg_left (base_sum p S) (by positivity : (0:ℝ) ≤ 3*M)
  have hb := (mul_le_mul (three p) (bonus_sum p S)
    (mul_nonneg (bpos p).le (sum_nonneg (fun i _ ↦ div_nonneg
      (by unfold bonus; split <;> positivity) (by positivity)))) (by norm_num))
  have hc := mul_le_mul (three p) ((geometric p S).trans (three p))
    (mul_nonneg (bpos p).le (sum_nonneg (fun _ _ ↦ by positivity))) (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hb (show 0 ≤ (↑(s-1:ℕ):ℝ)*W by positivity)
  rw [Nat.cast_sub hs,Nat.cast_one] at hd ⊢
  linarith only [ha,hd,mul_le_mul_of_nonneg_left hc hw]

lemma nonneg (p s S i : ℕ) (hm : 0 ≤ M) (hw : 0 ≤ W) : 0 ≤ bill p s S M W i := by
  have := bpos p
  unfold bill fee bonus
  split_ifs <;> positivity

def debit (p s S : ℕ) (M W : ℝ) (i : ℕ) := ⌊bill p s S M W i⌋₊ + 1

lemma total (p S : ℕ) (hs : 1 ≤ s) (hm : 0 ≤ M) (hw : 0 ≤ W) :
    (↑(∑ i ∈ range (s*S+1), debit p s S M W i):ℝ) ≤
      10*M + 15*s*W + ↑(s*S+1:ℕ) := by
  rw [Nat.cast_sum]
  have hh (i) : (debit p s S M W i:ℝ) ≤ bill p s S M W i + 1 := by
    rw [debit,Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (nonneg _ _ _ _ hm hw)) _
  refine (sum_le_sum (fun i _ ↦ hh i)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_range_succ,
    show bill p s S M W (s*S) = (M + 6*W) / base p S S by simp [bill]]
  linarith only [fees p S hs hm hw,div_le_self (by positivity : 0 ≤ M+6*W) (Nat.one_le_cast.mpr (pos p S S))]
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalPay

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {S A X Y i j l : ℕ} {M W ρ : ℝ}

def factor (p s l a : ℕ) : ℝ := if a = l then 1 else (radix p:ℝ)^(s-1)
def level (s S i : ℕ) := min (i/s) S
def target (p s S A i : ℕ) :=
  if i = s*S then A * radix p^S else nodes p s S A (i+1)

lemma scale_base (p S l : ℕ) :
    (base p S l:ℝ) / (radix p:ℝ)^l ≤ 1 := by
  rw [div_le_one (by have := (prime p).pos; positivity)]
  exact_mod_cast le p S l

lemma price (p S A i : ℕ) (hs : 0 < s) (hi : i ≤ s*S) (hm : 0 ≤ M) (hw : 0 ≤ W) :
    let a := level s S (i+1)
    let l := i/s
    let V := (nodes p s S A i:ℝ)*bill p s S M W i
    (a = l ∨ a = l+1) ∧
    factor p s l a * (A*M + degBase p * W * bonus p a * target p s S A i / (radix p:ℝ)^a) ≤ V ∧
    V ≤ (radix p:ℝ)^(s-1)*A*(M+6*W) := by
  have hq := (prime p).pos
  have hq1 : (1:ℝ) ≤ radix p := Nat.one_le_cast.mpr hq
  have hb := bpos p
  dsimp only
  rcases hi.eq_or_lt with rfl|hi
  · have he : level s S (s*S+1) = S := min_eq_right ((Nat.mul_div_cancel_left S hs).symm.le.trans
      (Nat.div_le_div_right (Nat.le_succ _)))
    rw [he,Nat.mul_div_cancel_left _ hs,nodes_end _ _ _ hs,bill,target,ite_eq_left rfl,ite_eq_left rfl,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc (A:ℝ) (base p S S:ℝ), mul_div_cancel₀ _
        (Nat.cast_ne_zero.mpr (pos p S S).ne')]
    refine ⟨Or.inl rfl,?_,?_⟩
    · rw [factor,ite_eq_left rfl,one_mul]
      have ht := (mul_le_mul_of_nonneg_left (bonus_le p S) hb.le).trans (bp p)
      rw [← mul_assoc _ (A:ℝ),mul_div_cancel_right₀ _ (by positivity : (radix p:ℝ)^S ≠ 0)]
      linarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ W*A)]
    rw [mul_assoc _ (A:ℝ)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1)
  rw [level,min_eq_left ((Nat.div_le_div_right (Nat.succ_le_of_lt hi)).trans_eq
    (Nat.mul_div_cancel_left _ hs)),target,ite_eq_right hi.ne,bill,ite_eq_right hi.ne,fee]
  have hv := pos p S (i/s)
  have hv' := scale_base p S (i/s)
  have hj := Nat.mod_lt i hs
  split
  next he =>
    obtain ⟨h1,h2⟩ := change_level p S A i hs he
    rw [h1,h2,factor,ite_eq_right (Nat.succ_ne_self _),bonus,ite_eq_right (Nat.succ_ne_zero _),
      nodes,he,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    refine ⟨Or.inr rfl,?_,?_⟩
    · have ht : (base p S (i/s+1):ℝ) ≤ base p S (i/s) * (radix p:ℝ) := by exact_mod_cast succ p S (i/s)
      rw [pow_succ]
      apply le_trans (b := (radix p:ℝ)^(s-1) * (A*M + degBase p*W*radix p*
        (A*(base p S (i/s)*(radix p:ℝ))) / ((radix p:ℝ)^(i/s)*radix p)))
      · gcongr
      exact le_of_eq (by field_simp)
    have ht := mul_le_mul (bp p) hv' (by positivity) (by norm_num)
    apply le_trans (b := (radix p:ℝ)^(s-1)*A*
      (M + (degBase p*radix p * ((base p S (i/s):ℝ)/(radix p:ℝ)^(i/s))) * W))
    · exact le_of_eq (by field_simp)
    rw [mul_one] at ht
    gcongr
  next he =>
    obtain ⟨h1,h2⟩ := within p S A i hs (by omega)
    rw [h1,h2,factor,ite_eq_left rfl,one_mul,nodes,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    refine ⟨Or.inl rfl,le_of_eq (by field_simp),?_⟩
    have ha : (radix p:ℝ)^(i % s) * bonus p (i/s) ≤ (radix p:ℝ)^(s-1) := by
      refine (mul_le_mul_of_nonneg_left (bonus_le p _) (by positivity)).trans ?_
      rw [← pow_succ]; exact pow_le_pow_right₀ hq1 (by omega)
    have hb' := mul_le_mul (bp p) hv' (by positivity) (by norm_num)
    rw [mul_one] at hb'
    apply le_trans (b := A*M + A*W*((degBase p*radix p *
      ((base p S (i/s):ℝ)/(radix p:ℝ)^(i/s))) * ((radix p:ℝ)^(i % s)*bonus p (i/s))))
    · exact le_of_eq (by field_simp)
    have h3 := mul_le_mul hb' ha (by unfold bonus; split <;> positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ A*W),
      mul_le_mul_of_nonneg_right (one_le_pow₀ hq1 (n := s-1)) (by positivity : (0:ℝ) ≤ A*M)]
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalPeak

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {S A X Y i j l : ℕ} {M W ρ : ℝ}

def gridCap (p s S A : ℕ) := radix p^S * (3 * (A * radix p^(s-1)))
def peak (p s S A : ℕ) (M W : ℝ) := (radix p:ℝ)^(s-1)*A*(M+6*W+((S:ℝ)+1))

lemma target_le (p S A i : ℕ) (hs : 0 < s) :
    target p s S A i ≤ radix p^(level s S (i+1)) * (A * radix p^(s-1)) := by
  unfold target
  split
  next he =>
    subst i
    rw [level,min_eq_right ((Nat.mul_div_cancel_left S hs).symm.le.trans
      (Nat.div_le_div_right (Nat.le_succ _))),mul_comm A (radix p^S)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos (prime p).pos _))
  next he =>
    by_cases hi : i < s*S
    · rw [level,min_eq_left ((Nat.div_le_div_right (Nat.succ_le_of_lt hi)).trans_eq
        (Nat.mul_div_cancel_left _ hs)),nodes,mul_left_comm,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (le ..))
        (Nat.pow_le_pow_right (prime p).pos (Nat.le_sub_one_of_lt (Nat.mod_lt _ hs)))
    have hh : S ≤ (i+1)/s := (Nat.mul_div_cancel_left S hs).symm.le.trans
      (Nat.div_le_div_right (by omega))
    rw [level,min_eq_right hh,mul_left_comm,← mul_assoc]
    have hb : S+1 ≤ radix p^S := Nat.lt_pow_self (prime p).one_lt
    exact (nodes_le _ _ _ _ hs).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))

lemma point (p S A i : ℕ) (hs : 0 < s) (hj : j < target p s S A i) :
    let a := level s S (i+1)
    let n := index p a j
    radix p^(S-a)*n < gridCap p s S A ∧ (n:ℝ) ≤ bonus p a * target p s S A i := by
  let a := level s S (i+1)
  have hh := idx p a _ j hj
  constructor
  · have h1 : (if a = 0 then 1 else radix p) ≤ 3 := by split <;> have := radix_choice p <;> omega
    have h2 := hh.trans_le (Nat.mul_le_mul h1 (target_le p S A i hs))
    have ht := Nat.mul_lt_mul_of_pos_left h2 (pow_pos (prime p).pos (S-a))
    rw [mul_left_comm 3 (radix p^level s S (i+1)),← mul_assoc,← pow_add,
      Nat.sub_add_cancel (show a ≤ S from min_le_right ..)] at ht
    exact ht
  · have h2 := Nat.cast_le (α := ℝ) |>.mpr hh.le
    rw [Nat.cast_mul,Nat.cast_ite,Nat.cast_one] at h2
    exact h2

lemma max_steps (p S A i : ℕ) (hs : 0 < s) (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hi : i ≤ s*S) :
    ((nodes p s S A i * debit p s S M W i:ℕ):ℝ) ≤ peak p s S A M W := by
  have hh := (price p S A i hs hi hm hw).2.2
  have ht := Nat.cast_le (α := ℝ) |>.mpr (nodes_le p S A i hs)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at ht
  rw [Nat.cast_mul,debit,Nat.cast_succ,peak]
  linarith only [hh,ht,mul_le_mul_of_nonneg_left (Nat.floor_le (nonneg p s S i hm hw))
    (Nat.cast_nonneg (nodes p s S A i) (α := ℝ))]
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalPrice

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {X Y S A i l : ℕ} {M W ρ G Z E : ℝ}

structure Costs (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (L : Fin (s-1) → ℕ) (B δ F ρ M W : ℝ) (p r J H D C k S A : ℕ) : Prop where
  size : 1 ≤ s
  start : 0 < A
  radius : 0 < ρ
  row_nn : 0 ≤ M
  box_nn : 0 ≤ W
  row : degBase p * (Module.finrank ℚ K * rowCost B F J H D C (gridCap p s S A) k) +
    D * (loss v p + ρ) ≤ A * M * ρ
  height : (↑(p^r:ℕ):ℝ) * boxCost u L 0 ≤ W * ρ
  max : peak p s S A M W * (ρ + 2 * loss v p) + loss v p ≤ budget s v u B δ

lemma factor_ge (p s l a : ℕ) : 1 ≤ factor p s l a := by
  unfold factor
  split
  · exact le_rfl
  exact one_le_pow₀ (Nat.one_le_cast.mpr (prime p).pos)

lemma deg (p s l a : ℕ) : (degree p s l a:ℝ) = factor p s l a * degBase p := by
  simp [degree,factor,degBase,mul_comm]

lemma bound_price (h : Costs v s u L B δ F ρ M W p r J H D C k S A)
    (hp : Depth v p r) (hi : i ≤ s*S)
    (hn : (n:ℝ) ≤ bonus p (level s S (i+1)) * target p s S A i) :
    cost s u L p r (i/s) (level s S (i+1)) n (rowCost B F J H D C (gridCap p s S A) k)
      + D * (loss v p + ρ) ≤ nodes p s S A i * bill p s S M W i * ρ := by
  let a := level s S (i+1)
  let e := factor p s (i/s) a
  have he : 1 ≤ e := factor_ge .. 
  have hρ := h.radius
  have hd := hp.loss_pos
  have hh := h.height
  have hw := h.box_nn
  have hb := bpos p
  have hq := (prime p).pos
  have hc := (price p S A i h.size hi h.row_nn h.box_nn).2.1
  have h1 := mul_le_mul_of_nonneg_left h.row (zero_le_one.trans he)
  have h2 := mul_le_mul hh hn (Nat.cast_nonneg _) (mul_nonneg hw hρ.le)
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2
    (by positivity : (0:ℝ) ≤ (radix p:ℝ)^a)) (show 0 ≤ e * degBase p by positivity)
  have h4 := le_mul_of_one_le_left (by positivity : 0 ≤ D * (loss v p + ρ)) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hρ.le)
  rw [cost,deg,Nat.cast_mul,Nat.cast_pow (radix p)]
  have h5 := h.row
  unfold e a at *
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h3,h4]
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalMoves

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {X Y S A i l : ℕ} {M W ρ G Z E : ℝ}

def spent (p s S : ℕ) (M W : ℝ) (i : ℕ) :=
  ∑ j ∈ range i, debit p s S M W j

def route (p s S A k : ℕ) (M W : ℝ) (i : ℕ) : Stage :=
  ⟨i/s,nodes p s S A i,k+1-spent p s S M W i⟩

lemma route_end (p S A k : ℕ) (M W : ℝ) (hs : 1 ≤ s) :
    (route p s S A k M W (s*S)).level = S := Nat.mul_div_cancel_left _ hs

lemma spent_le (p S : ℕ) (hs : 1 ≤ s) (hm : 0 ≤ M) (hw : 0 ≤ W)
    (hi : i ≤ s*S) (ht : 10*M + 15*s*W + ↑(s*S+1:ℕ) + m ≤ k+1) :
    spent p s S M W i + debit p s S M W i + m ≤ k+1 := by
  have h1 := total p S hs hm hw
  unfold spent
  rw [← sum_range_succ]
  have hh : ∑ j ∈ range (s*S+1), debit p s S M W j ≥
      ∑ j ∈ range (i+1), debit p s S M W j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ ↦ Nat.zero_le _)
  apply (Nat.add_le_add_right hh _).trans
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left h1 _).trans ht

theorem move (h : Costs v s u L B δ F ρ M W p r J H D C k S A)
    (hp : Depth v p r) (hi : i ≤ s*S) (hu : m ≤ k+1)
    (hd : spent p s S M W i + debit p s S M W i + m ≤ k+1) :
    Move v s u L B δ F ρ p r J H D C k S (route p s S A k M W i)
      ⟨level s S (i+1),target p s S A i,m⟩ := by
  let n := nodes p s S A i
  let d := debit p s S M W i
  let R := n * bill p s S M W i * ρ - D * (loss v p + ρ)
  have hρ := h.radius
  have hl := hp.loss_pos
  have he : (n:ℝ)*bill p s S M W i * ρ < (n*d:ℕ)*ρ := by
    rw [Nat.cast_mul]
    apply mul_lt_mul_of_pos_right _ hρ
    apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr (nodes_pos p s S h.start i))
    unfold d debit
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  refine ⟨(price p S A i h.size hi h.row_nn h.box_nn).1,min_le_right _ _,hu,
    d,gridCap p s S A,R,?_,?_,?_,?_⟩
  · change debit p s S M W i + m ≤ k+1-spent p s S M W i
    omega
  · change R + D*loss v p + D*ρ < (n*d:ℕ)*ρ
    unfold R
    linarith only [he]
  · refine le_trans ?_ h.max
    change R + D*loss v p + errorCost v p n d ≤ _
    have ht : (↑(n*d:ℕ):ℝ) ≤ peak p s S A M W := max_steps p S A i h.size h.row_nn h.box_nn hi
    have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ρ+2*loss v p)
    unfold R errorCost
    rw [Nat.cast_mul] at hh he
    linarith only [he,hh,mul_nonneg (Nat.cast_nonneg D) hρ.le]
  intro j hj
  obtain ⟨ha,hb⟩ := point p S A i h.size hj
  exact ⟨ha,le_sub_iff_add_le.mpr (bound_price h hp hi hb)⟩
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalTable

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Polynomial Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)
namespace Path
variable {X Y S A i l : ℕ} {M W ρ G Z E : ℝ}

structure Table (v : FinitePlace K) (s : ℕ) (u : Fin (s-1) → K)
    (B δ : ℝ) (p r : ℕ) where
  A : ℕ
  S : ℕ
  J : ℕ
  H : ℕ
  D : ℕ
  C : ℕ
  k : ℕ
  X : ℕ
  Y : ℕ
  L : Fin (s-1) → ℕ
  F : ℝ
  M : ℝ
  W : ℝ
  G : ℝ
  Z : ℝ
  E : ℝ
  a : ℕ
  ρ : ℝ
  depth : 1 ≤ a
  gain : ρ ≤ reserve r a*log (normQ v)
  large : 1 ≤ F
  sides : ∀ i, (L i:ℝ) ≤ F
  support : 0 < J
  capacity : (J-1)*normQ v^a < ∏ i, (L i+1)
  block : 1 ≤ H
  coeff : 1 ≤ C
  count : startCount s u L B F p r J H D C A k S
  cost : Costs v s u L B δ F ρ M W p r J H D C k S A
  mult : 10*M + 15*s*W + ↑(s*S+1:ℕ) + ↑(s*Y+1:ℕ) ≤ k+1
  nodes : s*X < A * radix p^S
  wide : Width s u L D X Y G Z E

lemma steps (h : Costs v s u L B δ F ρ M W p r J H D C k S A) (hp : Depth v p r)
    (ht : 10*M + 15*s*W + ↑(s*S+1:ℕ) + m ≤ k+1)
    (hi : i < s*S) : Move v s u L B δ F ρ p r J H D C k S
      (route p s S A k M W i) (route p s S A k M W (i+1)) := by
  have hs := h.size
  have he : (route p s S A k M W (i+1)).level = level s S (i+1) :=
    (min_eq_left ((Nat.div_le_div_right (Nat.succ_le_of_lt hi)).trans_eq
      (Nat.mul_div_cancel_left S hs))).symm
  have hd := spent_le p S hs h.row_nn h.box_nn hi.le ht
  have hn : (route p s S A k M W (i+1)).nodes = target p s S A i :=
    (ite_eq_right hi.ne).symm
  have ha : spent p s S M W (i+1) = spent p s S M W i + debit p s S M W i := sum_range_succ ..
  have ht' := move (m := k+1-spent p s S M W (i+1)) h hp hi.le (Nat.sub_le ..) (by omega)
  rw [← he,← hn] at ht'
  exact ht'

theorem no_table (hc : Core v s u t B δ p r) (T : Table v s u B δ p r) : False := by
  have h := hc.toUnitInput
  obtain ⟨Q,hQ⟩ := slice h T.support T.depth T.capacity T.large T.sides
  have hb (i) : ‖Q.freq i‖ ≤ exp (-(loss v p + T.ρ)) :=
    (hQ i).trans (exp_le_exp.mpr (neg_le_neg (add_le_add_right T.gain _)))
  have hs := T.cost.size
  let R := route p s T.S T.A T.k T.M T.W
  have hz : Schedule v s u T.L B δ T.F T.ρ p r T.J T.H T.D T.C T.k T.S (s*T.S) R := by
    refine ⟨T.support,T.large,T.sides,T.block,T.coeff,T.cost.radius,by simp [R,route],
      by simp [R,route,spent],?_,fun i hi ↦ steps T.cost h.config T.mult hi⟩
    simpa [R,route,nodes_zero] using T.count
  have hd := spent_le p T.S hs T.cost.row_nn T.cost.box_nn le_rfl T.mult
  have hf := move T.cost h.config le_rfl (by omega) hd
  have hl : level s T.S (s*T.S+1) = T.S := min_eq_right
    ((Nat.mul_div_cancel_left T.S hs).symm.le.trans (Nat.div_le_div_right (Nat.le_succ _)))
  rw [hl,target,ite_eq_left rfl] at hf
  exact T.wide.exclude hc (Q.obstruction h hb hz (route_end _ _ _ _ _ _ hs) hf
    (T.wide.schedule T.nodes (Nat.lt_succ_self _)))
end Path

end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
