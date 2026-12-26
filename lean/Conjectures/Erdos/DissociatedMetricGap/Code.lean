import Mathlib

/-
Modified from Astra963 (Base, Selection, Steps, Residues, Averages, Ladder, Profiles, Moduli) in Chris Ozols,
Dissociated subsets of arbitrary real sets, DOI 10.5281/zenodo.25137984.
https://github.com/cozuya/erdos-963-dissociated/tree/008501885acae25b3cad14a35a13ad80fba2820b
As recorded in PROVENANCE.md, the mathematical and formal work was
produced by GPT-6.3 Astra under Ozols's direction. Module port by Claude Code.
Apache License 2.0 applies. This adaptation updates imports, namespaces
and the proof environment, retaining only the needed material.
The cube-root construction is from the GPT-6 Astra work on Erdős 1
in Boris Alexeev’s lean-proofs, revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
License copy in the repository root and at
https://raw.githubusercontent.com/cozuya/erdos-963-dissociated/008501885acae25b3cad14a35a13ad80fba2820b/LICENSE
-/

namespace Gap963.Oz
open Finset

variable {ι : Type*} [Fintype ι]

def BalancedModular (q : ℕ) (v : ι → ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i) = 0 →
    (q : ℤ) ∣ ∑ i, e i * (v i : ℤ) → e = 0

lemma zero_of_tail {t : ℕ} {e : Fin (t+1) → ℤ}
    (h0 : e 0 = 0) (h1 : (fun i : Fin t => e i.succ) = 0) : e = 0 := by
  ext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun h1 i

end Gap963.Oz

/-! Peeling off an integer carry from the scaled average in the first slot.
Slot numbers start at 0. A list is applied from left to right. -/

namespace Gap963.Oz.Sweep
open Finset

def touches (i : ℕ) : List ℕ → Prop
  | [] => i = 0
  | j :: _ => i+1 = j ∨ j+1 = i

def Walk : List ℕ → Prop
  | [] => True
  | i :: w => touches i w ∧ Walk w

def unitZ : ℕ → ℤ := fun j => if j = 0 then 1 else 0

def pulse (i : ℕ) : ℕ → ℤ := fun j => if j = i ∨ j = i+1 then 1 else 0

def twice (i : ℕ) (u : ℕ → ℤ) : ℕ → ℤ :=
  fun j => if j = i ∨ j = i+1 then u i + u (i+1) else 2*u j

def out : List ℕ → (ℕ → ℤ) → ℤ
  | [],u => u 0
  | i :: w,u => out w (twice i u)

def weight : (w : List ℕ) → Fin w.length → ℤ
  | [] => Fin.elim0
  | i :: w => Fin.cons (out w (pulse i)) (fun j => 2*weight w j)

theorem out_lin (w : List ℕ) (u v : ℕ → ℤ) (a b : ℤ) :
    out w (fun j => a*u j + b*v j) = a*out w u + b*out w v := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih =>
    have h : twice i (fun j => a*u j+b*v j) =
        fun j => a*twice i u j + b*twice i v j := by
      funext j
      unfold twice
      split <;> ring
    simp only [out,h,ih]

theorem out_mul (w : List ℕ) (a : ℤ) (u : ℕ → ℤ) :
    out w (fun j => a*u j) = a*out w u := by
  simpa using out_lin w u u a 0

theorem out_split (w : List ℕ) (i : ℕ) (u : ℕ → ℤ) :
    ∃ z : ℤ, out (i :: w) u = (u i + u (i+1)) * out w (pulse i) + 2*z := by
  let v := fun j => if j = i ∨ j = i+1 then 0 else u j
  refine ⟨out w v, ?_⟩
  rw [← out_lin, out]
  congr 1
  funext j
  dsimp [v,twice,pulse]
  split <;> simp

theorem out_odd (w : List ℕ) (i : ℕ) (hw : Walk w) (hi : touches i w) :
    ∃ t : ℤ, out w (pulse i) = 2*t+1 := by
  induction w generalizing i with
  | nil =>
    simp only [touches] at hi
    exact ⟨0,by simp [out,pulse,hi]⟩
  | cons j w ih =>
    obtain ⟨t,ht⟩ := ih j hw.2 hw.1
    obtain ⟨z,hz⟩ := out_split w j (pulse i)
    have hp : pulse i j + pulse i (j+1) = 1 := by
      simp only [touches] at hi
      unfold pulse
      split_ifs <;> omega
    rw [hp,one_mul,ht] at hz
    exact ⟨t+z,by omega⟩

def advance (i : ℕ) (u : ℕ → ℤ) (a : ℤ) : ℕ → ℤ :=
  fun j => if j = i ∨ j = i+1 then a else u j

theorem out_advance (w : List ℕ) (i : ℕ) (u : ℕ → ℤ) (a e : ℤ)
    (ha : u i + u (i+1) + e = 2*a) :
    out (i :: w) u + e*out w (pulse i) = 2*out w (advance i u a) := by
  have h : (fun j => (1:ℤ)*twice i u j + e*pulse i j) =
      fun j => 2*advance i u a j := by
    funext j
    simp only [twice,one_mul,pulse,advance]
    split <;> simp [ha]
  have hv := congrArg (out w) h
  rw [out_lin,out_mul,one_mul] at hv
  exact hv

theorem combine (w : List ℕ) (i : ℕ) (e : Fin (i::w).length → ℤ) :
    ∑ j, e j * weight (i::w) j =
      e 0 * out w (pulse i) + 2*∑ j, e j.succ * weight w j := by
  change (∑ j : Fin (w.length+1), e j * (Fin.cons (out w (pulse i))
    (fun k => 2*weight w k) : Fin (w.length+1) → ℤ) j) = _
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_left_comm (2:ℤ)]

theorem peel {w : List ℕ} {i : ℕ} (hw : Walk (i::w)) (u : ℕ → ℤ)
    (e : Fin (i::w).length → ℤ)
    (hz : out (i::w) u + ∑ j, e j * weight (i::w) j = 0) :
    ∃ a : ℤ, u i + u (i+1) + e 0 = 2*a ∧
      out w (advance i u a) + ∑ j, e j.succ * weight w j = 0 := by
  rw [combine] at hz
  obtain ⟨z,hs⟩ := out_split w i u
  obtain ⟨t,ht⟩ := out_odd w i hw.2 hw.1
  let y := u i + u (i+1) + e 0
  have hy : 2 ∣ y := by
    refine ⟨-(z + (∑ j, e j.succ * weight w j) + t*y), ?_⟩
    unfold y
    rw [hs,ht] at hz
    linear_combination hz
  obtain ⟨a,ha⟩ := hy
  refine ⟨a,ha, ?_⟩
  have hd := out_advance w i u a (e 0) ha
  omega

end Gap963.Oz.Sweep

/-! An adjacent averaging walk produces balanced modular labels. -/

namespace Gap963.Oz.Sweep
open Finset

lemma moving_pair {α : Type*} [AddCommGroup α] (u v : ℕ → α) {i B : ℕ} (hi : i+1 < B)
    (hout : ∀ j, j ≠ i → j ≠ i+1 → v j = u j) :
    ∑ j ∈ range B, v j = ∑ j ∈ range B, u j + (v i + v (i+1) - (u i + u (i+1))) := by
  have hsub : ({i,i+1} : Finset ℕ) ⊆ range B := by
    intro x hx
    simp at hx ⊢
    omega
  have hd : ∑ j ∈ {i,i+1}, (v j-u j) = ∑ j ∈ range B, (v j-u j) := by
    apply sum_subset hsub
    intro j _ hj
    simp at hj
    rw [hout j hj.1 hj.2,sub_self]
  rw [sum_sub_distrib] at hd
  simp only [sum_sub_distrib, sum_pair (show i ≠ i+1 by omega)] at hd
  rw [hd]
  abel

private theorem update_sum (u : ℕ → ℤ) {i B : ℕ} (hi : i+1 < B) (a e : ℤ)
    (ha : u i+u (i+1)+e = 2*a) :
    ∑ j ∈ range B, advance i u a j = ∑ j ∈ range B, u j + e := by
  rw [moving_pair u _ hi (fun j h h' => by simp [advance,h,h'])]
  simp [advance]
  omega

private theorem update_anti {u : ℕ → ℤ} (hu : Antitone u)
    {i : ℕ} {a : ℤ} (ha : u (i+1) ≤ a) (ha' : a ≤ u i) :
    Antitone (advance i u a) := by
  intro j k hjk
  unfold advance
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact ha'.trans (hu (by omega))
  · exact (hu (show i+1 ≤ k by omega)).trans ha
  · exact hu hjk

theorem mass_zero {w : List ℕ} (hw : Walk w) (u : ℕ → ℤ)
    (hu : Antitone u) (hp : ∀ i, 0 ≤ u i)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w u + ∑ j, e j * weight w j = 0)
    (B : ℕ) (hB : ∀ i ∈ w, i+1 < B) :
    (∑ j ∈ range B, u j) + ∑ j, e j = 0 := by
  induction w generalizing u with
  | nil =>
    have hz₀ : u 0 = 0 := by simpa [out] using hz
    have hv : ∀ j, u j = 0 := fun j => le_antisymm ((hu (Nat.zero_le j)).trans_eq hz₀) (hp j)
    simp [hv]
  | cons i w ih =>
    obtain ⟨a, ha, hq⟩ := peel hw u e hz
    have hh := abs_le.mp (he 0)
    have hle := hu (show i ≤ i+1 by omega)
    have h₁ : u (i+1) ≤ a := by omega
    have h₂ : a ≤ u i := by omega
    have hp' : ∀ j, 0 ≤ advance i u a j := by
      intro j
      unfold advance
      split
      · exact (hp _).trans h₁
      · exact hp j
    have ht := ih hw.2 _ (update_anti hu h₁ h₂) hp' (fun j => e j.succ)
      (fun j => he j.succ) hq (fun j hj => hB j (List.mem_cons_of_mem i hj))
    rw [update_sum u (hB i (by simp)) _ _ ha] at ht
    change _ + ∑ j : Fin (w.length+1), e j = 0
    rw [Fin.sum_univ_succ]
    omega

theorem empty_zero {w : List ℕ} (hw : Walk w)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w 0 + ∑ j, e j * weight w j = 0) : e = 0 := by
  induction w with
  | nil => ext i; exact Fin.elim0 i
  | cons i w ih =>
    obtain ⟨a, ha, hq⟩ := peel hw 0 e hz
    simp only [Pi.zero_apply,zero_add] at ha
    have hh := abs_le.mp (he 0)
    have hu : advance i 0 a = 0 := by
      ext j
      simp [advance,show a = 0 by omega]
    rw [hu] at hq
    have ht := ih hw.2 (fun j => e j.succ) (fun j => he j.succ) hq
    ext j
    change Fin (w.length+1) at j
    cases j using Fin.cases with
    | zero => exact show e 0 = 0 by omega
    | succ j => exact congrFun ht j

private theorem scaled_zero {w : List ℕ} (hw : Walk w)
    (x : ℤ) (hx : 0 ≤ x) (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hb : ∑ i, e i = 0) (hz : x*out w unitZ + ∑ j, e j * weight w j = 0) : x = 0 := by
  obtain ⟨B,hB⟩ : ∃ B : ℕ, ∀ i ∈ w, i+1 < B := by
    refine ⟨w.toFinset.sup id + 2,fun i hi => ?_⟩
    have hv : i ≤ w.toFinset.sup id := le_sup (f := id) (List.mem_toFinset.mpr hi)
    omega
  let u := fun j => x*unitZ j
  have hu : Antitone u := by
    intro i j hij
    unfold u unitZ
    split_ifs <;> simp <;> omega
  have hp : ∀ j, 0 ≤ u j := by
    intro j
    unfold u unitZ
    split <;> simp [hx]
  rw [← out_mul] at hz
  have hm := mass_zero hw u hu hp e he hz (B+1) (fun i hi => by have := hB i hi; omega)
  rw [hb] at hm
  simpa [u,unitZ,mul_ite] using hm

theorem relation_zero {w : List ℕ} (hw : Walk w)
    (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hb : ∑ i, e i = 0) (hd : out w unitZ ∣ ∑ j, e j * weight w j) : e = 0 := by
  obtain ⟨x,hx⟩ := hd
  have hx₀ : x = 0 := by
    rcases le_total 0 x with h|h
    · apply scaled_zero hw x h (-e) (by simpa using he) (by simp [hb])
      simp only [Pi.neg_apply, neg_mul,sum_neg_distrib,hx]
      ring
    · have := scaled_zero hw (-x) (by omega) e he hb (by rw [hx]; ring)
      omega
  apply empty_zero hw e he
  have hout : out w 0 = 0 := by simpa using! out_mul w 0 0
  rw [hout,hx,hx₀,mul_zero,zero_add]

theorem modular {w : List ℕ} (hw : Walk w) (hq : 0 < out w unitZ) :
    ∃ c : Fin w.length → ℕ, (∀ i, c i < (out w unitZ).toNat) ∧
       BalancedModular (out w unitZ).toNat c := by
  let q := out w unitZ
  let c := fun i => (weight w i % q).toNat
  have hr (i) : (c i : ℤ) = weight w i % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  refine ⟨c,fun i => ?_,?_⟩
  · have := Int.emod_lt_of_pos (weight w i) hq
    have := hr i
    unfold q at *
    omega
  · intro e he hb hd
    rw [Int.toNat_of_nonneg hq.le] at hd
    apply relation_zero hw e he hb
    have h : out w unitZ ∣ (∑ j, e j * weight w j) - (∑ j, e j * (c j : ℤ)) := by
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro j _
      rw [← mul_sub,hr]
      exact dvd_mul_of_dvd_right Int.dvd_self_sub_emod _
    exact (dvd_sub_left hd).mp h

end Gap963.Oz.Sweep

/-! Real adjacent averages and monotone bounds on initial sums. -/

noncomputable section
namespace Gap963.Oz.Sweep
open Finset

def unit : ℕ → ℝ := fun i => (unitZ i : ℝ)

def mix (i : ℕ) (u : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = i ∨ j = i+1 then (u i + u (i+1))/2 else u j

def run : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [],u => u
  | i::w,u => run w (mix i u)

theorem run_append (w v : List ℕ) (u : ℕ → ℝ) :
    run (w++v) u = run v (run w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih => exact ih _

theorem run_mul (w : List ℕ) (a : ℝ) (u : ℕ → ℝ) :
    run w (fun j => a*u j) = fun j => a*run w u j := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    have h : mix i (fun j => a*u j) = fun j => a*mix i u j := by
      funext j
      unfold mix
      split <;> ring
    simp only [run,h,ih]

theorem out_eq (w : List ℕ) (u : ℕ → ℤ) :
    (out w u : ℝ) = 2^w.length * run w (fun j => (u j : ℝ)) 0 := by
  induction w generalizing u with
  | nil => simp [out,run]
  | cons i w ih =>
    have h : (fun j => (twice i u j : ℝ)) =
        fun j => 2*mix i (fun k => (u k : ℝ)) j := by
      funext j
      unfold twice mix
      split <;> push_cast <;> ring
    rw [out,ih,h,run_mul,run,List.length_cons,pow_succ]
    ring

theorem run_pos (w : List ℕ) (u : ℕ → ℝ) (hu : 0 < u 0) (hn : ∀ j, 0 ≤ u j) :
    0 < run w u 0 := by
  induction w generalizing u with
  | nil => exact hu
  | cons i w ih =>
    rw [run]
    apply ih
    · unfold mix
      split
      · have : i = 0 := by omega
        rw [this]
        exact half_pos (add_pos_of_pos_of_nonneg hu (hn _))
      · exact hu
    · intro j
      unfold mix
      split
      · exact div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
      · exact hn _

theorem schedule_modulus {w : List ℕ} (hw : Walk w) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) = 2^w.length * run w unit 0 ∧
      ∃ c : Fin w.length → ℕ, (∀ i, c i < q) ∧ BalancedModular q c := by
  have hp : 0 < run w unit 0 := by
    apply run_pos _ _ (by norm_num [unit,unitZ])
    intro j
    simp only [unit,unitZ]
    split <;> norm_num
  have ho : (out w unitZ : ℝ) = 2^w.length * run w unit 0 := out_eq _ _
  have h : 0 < out w unitZ := by
    have hh : (0 : ℝ) < out w unitZ := ho.symm ▸ mul_pos (by positivity) hp
    exact_mod_cast hh
  refine ⟨(out w unitZ).toNat, by omega, ?_, modular hw h⟩
  rw [← ho]
  exact_mod_cast Int.toNat_of_nonneg h.le

def pre (u : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range j, u k

theorem pre_same {i j : ℕ} (h : j ≠ i+1) (u : ℕ → ℝ) :
    pre (mix i u) j = pre u j := by
  rcases lt_or_gt_of_ne h with h|h
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    exact ite_eq_right (by omega)
  · unfold pre
    rw [moving_pair u (mix i u) h (fun j hj hj' => by simp [mix,hj,hj'])]
    simp [mix]

theorem pre_mix (i : ℕ) (u : ℕ → ℝ) :
    pre (mix i u) (i+1) = (pre u i + pre u (i+2))/2 := by
  rw [show pre (mix i u) (i+1) = pre (mix i u) i + mix i u i from sum_range_succ _ _,
    pre_same (by omega)]
  simp [mix,pre,sum_range_succ]
  ring

theorem pre_zero (u : ℕ → ℝ) : pre u 0 = 0 := by simp [pre]

theorem pre_one (u : ℕ → ℝ) : pre u 1 = u 0 := by simp [pre]

/-- A list of moves improves every bound at an index that it visits.
The older envelope must be concave at the visited indices. -/
theorem pre_pass (w : List ℕ) (F : ℕ → ℝ)
    (hc : ∀ i ∈ w, (F i + F (i+2))/2 ≤ F (i+1))
    (u : ℕ → ℝ) (hu : ∀ i, pre u i ≤ F i) :
    (∀ i, pre (run w u) i ≤ F i) ∧
    ∀ i ∈ w, pre (run w u) (i+1) ≤ (F i + F (i+2))/2 := by
  induction w generalizing u with
  | nil => exact ⟨hu,by simp⟩
  | cons i w ih =>
    have hi : pre (mix i u) (i+1) ≤ (F i + F (i+2))/2 := by
      rw [pre_mix]
      exact div_le_div_of_nonneg_right (add_le_add (hu _) (hu _)) (by norm_num)
    have hm : ∀ j, pre (mix i u) j ≤ F j := by
      intro j
      by_cases hj : j = i+1
      · exact hj ▸ hi.trans (hc i (by simp))
      · simpa only [pre_same hj] using hu j
    rw [run]
    obtain ⟨ha,hb⟩ := ih (fun k hk => hc k (by simp [hk])) _ hm
    refine ⟨ha,fun j hj => ?_⟩
    by_cases h : j ∈ w
    · exact hb j h
    have he : j = i := (List.mem_cons.mp hj).resolve_right h
    subst j
    suffices hh : ∀ v : ℕ → ℝ, pre (run w v) (i+1) = pre v (i+1) by
      rw [hh]
      exact hi
    clear ha hb hc ih hj
    induction w with
    | nil => exact fun _ => rfl
    | cons k w ih =>
      intro v
      rw [run,ih (fun h' => h (List.mem_cons_of_mem k h')),pre_same (by simp at h; omega)]

end Gap963.Oz.Sweep
end

/-! Finite walks used for the explicit modular estimate. -/

namespace Gap963.Oz.Sweep

def Line : ℕ → List ℕ → ℕ → Prop
  | i,[],b => i = b
  | i,j::w,b => (i+1=j ∨ j+1=i) ∧ Line j w b

lemma line_join {a b c : ℕ} {w v : List ℕ} (hw : Line a w b) (hv : Line b v c) :
    Line a (w++v) c := by
  induction w generalizing a with
  | nil =>
    have h : a=b := hw
    exact h.symm ▸ hv
  | cons i w ih => exact ⟨hw.1,ih hw.2⟩

lemma line_walk {a : ℕ} {w : List ℕ} (hw : Line a w 0) : Walk (a::w) := by
  induction w generalizing a with
  | nil => exact ⟨hw,trivial⟩
  | cons i w ih => exact ⟨hw.1,ih hw.2⟩

def updown (a : ℕ) : ℕ → List ℕ
  | 0 => [a+1,a]
  | n+1 => (a+1)::(updown (a+1) n ++ [a])

lemma updown_path (a n : ℕ) : Line a (updown a n) a := by
  induction n generalizing a with
  | zero => exact ⟨Or.inl rfl,Or.inr rfl,rfl⟩
  | succ n ih =>
    rw [updown]
    exact ⟨Or.inl rfl, line_join (ih (a+1)) ⟨Or.inr rfl,rfl⟩⟩

lemma updown_length (a n : ℕ) : (updown a n).length = 2*(n+1) := by
  induction n generalizing a with
  | zero => simp [updown]
  | succ n ih => simp [updown,ih]; omega

lemma updown_mem (a n i : ℕ) : i ∈ updown a n ↔ a ≤ i ∧ i < a+n+2 := by
  induction n generalizing a with
  | zero => simp [updown];omega
  | succ n ih => simp [updown,ih];omega

def passes (L : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => passes L n ++ updown 0 (L-2)

lemma passes_path (L n : ℕ) : Line 0 (passes L n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact line_join ih (updown_path _ _)

lemma passes_length {L : ℕ} (h : 2 ≤ L) (n : ℕ) :
    (passes L n).length = 2*(L-1)*n := by
  induction n with
  | zero => simp [passes]
  | succ n ih =>
    rw [passes,List.length_append,updown_length,ih,show L-2+1=L-1 by omega]
    ring

def circuit : ℕ → List ℕ
  | 0 => []
  | n+1 => circuit n ++ passes (n+2) (n+4)

lemma circuit_path (n : ℕ) : Walk (0::circuit n) := by
  apply line_walk
  induction n with
  | zero => rfl
  | succ n ih => exact line_join ih (passes_path _ _)

lemma circuit_length (n : ℕ) : (0::circuit n).length ≤ (n+2)^3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.length_cons,circuit,List.length_append,passes_length (by omega),
      show n+2-1=n+1 by omega]
    rw [List.length_cons] at ih
    nlinarith

end Gap963.Oz.Sweep

/-! Quadratic upper profiles for initial sums, with a linear interpolation
during the transition from width L to L+1. -/

noncomputable section
namespace Gap963.Oz.Sweep

def curve (L i : ℕ) : ℝ := if i ≤ L then 1-(((L:ℝ)-i)/L)^2 else 1

def interp (L j i : ℕ) : ℝ :=
  (((L:ℝ)+2-j)*curve L i + j*curve (L+1) i)/(L+2)

private theorem curve_step {L i : ℕ} (hL : 2 ≤ L) :
    curve L i - curve (L+1) i ≤ ((L:ℝ)+2)/(2*((L:ℝ)+1)^2) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  have hc : 1/(2*(L:ℝ)+1) ≤ (L+2:ℝ)/(2*(L+1)^2) := by
    field_simp
    nlinarith
  apply le_trans _ hc
  by_cases hi : i ≤ L
  · simp only [curve,hi,show i ≤ L+1 by omega,ite_true]
    push_cast
    field_simp
    nlinarith only [sq_nonneg (((L:ℝ)+1)*L - (2*L+1)*i)]
  · have h : curve (L+1) i = 1 := by
      unfold curve
      split
      · rw [show i=L+1 by omega];simp
      · rfl
    rw [h,curve,ite_eq_right hi,sub_self]
    positivity

private theorem curve_drop {L i : ℕ} (hi : i < L) :
    (curve L i + curve L (i+2))/2 + 1/(2*(L:ℝ)^2) ≤ curve L (i+1) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  simp only [curve,show i ≤ L by omega,show i+1 ≤ L by omega,ite_true]
  split
  · push_cast
    field_simp
    linarith
  · rw [show L = i+1 by omega]
    push_cast
    field_simp
    linarith

theorem interp_drop {L i j : ℕ} (hL : 2 ≤ L) (hi : i < L) (hj : j < L+2) :
    (interp L j i + interp L j (i+2))/2 ≤ interp L (j+1) (i+1) ∧
    interp L (j+1) (i+1) ≤ interp L j (i+1) := by
  have hp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hn : (j:ℝ) < L+2 := by exact_mod_cast hj
  have hx : 1/(2*((L:ℝ)+1)^2) ≤ 1/(2*(L:ℝ)^2) := by
    gcongr
    linarith
  have h₁ := curve_drop hi
  have h₂ := curve_drop (i := i) (L := L+1) (by omega)
  have h₃ := curve_step (i := i+1) hL
  push_cast at h₂
  have h₄ : curve (L+1) (i+1) ≤ curve L (i+1) := by
    simp only [curve,show i+1≤L by omega,show i+1≤L+1 by omega,ite_true]
    refine sub_le_sub_left ?_ _
    have h : (i:ℝ)+1 ≤ L := by exact_mod_cast (show i+1≤L by omega)
    push_cast
    have hs : 0 ≤ ((L:ℝ)-((i:ℝ)+1))/L := div_nonneg (by linarith) hp.le
    apply pow_le_pow_left₀ hs
    field_simp
    linarith
  unfold interp
  push_cast
  constructor
  · have ht := mul_le_mul_of_nonneg_left (h₁.trans' (add_le_add le_rfl hx))
      (show 0 ≤ (L:ℝ)+2-j by linarith)
    have hu := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j)
    rw [div_eq_mul_one_div ((L:ℝ)+2)] at h₃
    rw [← add_div, div_right_comm, div_le_div_iff_of_pos_right (by positivity)]
    linarith only [ht,hu,h₃]
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith

theorem interp_out {L i : ℕ} (hi : i = 0 ∨ L < i) (hL : 2 ≤ L) (j : ℕ) :
    interp L j i = interp L (j+1) i := by
  have h : curve (L+1) i = curve L i := by
    rcases hi with h|h
    · subst i
      simp [curve,show L≠0 by omega,show (L:ℝ)+1≠0 by positivity]
    · by_cases he : i = L+1
      · subst i; simp [curve]
      · simp [curve,show ¬i≤L by omega,show ¬i≤L+1 by omega]
  unfold interp
  rw [h]
  push_cast
  ring

theorem interp_base (L i : ℕ) : interp L 0 i = curve L i := by
  unfold interp
  simp
  field_simp

theorem interp_final (L i : ℕ) : interp L (L+2) i = curve (L+1) i := by
  unfold interp
  push_cast
  rw [sub_self,zero_mul,zero_add]
  field_simp

theorem pre_stages {L j : ℕ} (hL : 2 ≤ L) (hj : j ≤ L+2)
    {u : ℕ → ℝ} (hu : ∀ i, pre u i ≤ curve L i) (i : ℕ) :
    pre (run (passes L j) u) i ≤ interp L j i := by
  induction j generalizing i with
  | zero =>
    rw [interp_base]
    exact hu _
  | succ j ih =>
    rw [passes,run_append]
    have hm : ∀ k, k ∈ updown 0 (L-2) ↔ k < L := by
      intro k; rw [updown_mem]; omega
    have hc : ∀ k ∈ updown 0 (L-2),
        (interp L j k + interp L j (k+2))/2 ≤ interp L j (k+1) := by
      intro k hk
      obtain ⟨h₁,h₂⟩ := interp_drop hL ((hm k).mp hk) hj
      exact h₁.trans h₂
    obtain ⟨ha,hb⟩ := pre_pass _ _ hc _ (ih (by omega))
    by_cases h : i = 0 ∨ L < i
    · rw [←interp_out h hL]; exact ha i
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (hb k ((hm k).mpr (by omega))).trans (interp_drop hL (by omega) hj).1

theorem pre_circuit (n i : ℕ) :
    pre (run (0::circuit n) unit) i ≤ curve (n+2) i := by
  induction n generalizing i with
  | zero =>
    change pre (mix 0 unit) i ≤ curve 2 i
    by_cases hi : i = 0
    · subst i; norm_num [pre_zero,curve]
    by_cases hh : i = 1
    · subst i; norm_num [pre_one,mix,unit,unitZ,curve]
    rw [pre_same (i:=0) (by omega)]
    have he : pre unit i = 1 := by
      simp [pre,unit,unitZ,Finset.mem_range,hi]
    rw [he]
    by_cases h₂ : i = 2
    · subst i; norm_num [curve]
    simp [curve, show ¬i ≤ 2 by omega]
  | succ n ih =>
    rw [circuit,←List.cons_append,run_append]
    have h := pre_stages (L:=n+2) (by omega) (le_refl _) ih i
    rw [interp_final] at h
    exact h

theorem head_bound (n : ℕ) : ((n:ℝ)+2) * run (0::circuit n) unit 0 ≤ 2 := by
  have h := pre_circuit n 1
  rw [pre_one,curve,ite_eq_left (by omega)] at h
  push_cast at h
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  field_simp
  linarith

end Gap963.Oz.Sweep
end

/-! Balanced modular labels with a cube-root saving. -/

open Finset
namespace Gap963.Oz

def Good (r K : ℕ) : Prop :=
  ∃ (q : ℕ) (c : Fin r → ℕ), 0 < q ∧ K * q ≤ 2 * 2^r ∧
    (∀ i, c i < q) ∧ BalancedModular q c

open Sweep in
private theorem good_initial (k : ℕ) : Good (0::circuit k).length (k+2) := by
  obtain ⟨q,hq,he,c,hc,hb⟩ := schedule_modulus (circuit_path k)
  refine ⟨q,c,hq,?_,hc,hb⟩
  have h : ((k:ℝ)+2) * q ≤ 2 * (2:ℝ)^(0::circuit k).length := by
    rw [he, mul_left_comm, mul_comm 2 ((2:ℝ)^_)]
    exact mul_le_mul_of_nonneg_left (head_bound k) (by positivity)
  exact_mod_cast h

private theorem good_succ {r K : ℕ} (h : Good r K) : Good (r+1) K := by
  obtain ⟨q,c,hq,hc,hl,hb⟩ := h
  refine ⟨2*q, Fin.cons 1 (fun i => 2*c i), by omega, ?_, ?_, ?_⟩
  · rw [pow_succ]
    nlinarith
  · intro i
    cases i using Fin.cases with
    | zero => simpa using (show 1 < 2*q by omega)
    | succ i => simpa using hl i
  · intro e he hbal hrel
    rw [Fin.sum_univ_succ] at hbal hrel
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      mul_one] at hrel
    have h2 : (∑ i : Fin r, e i.succ * (2 * (c i : ℤ))) =
        2 * ∑ i : Fin r, e i.succ * (c i : ℤ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [h2] at hrel
    obtain ⟨z,hz⟩ := hrel
    rw [mul_assoc] at hz
    have h0 : e 0 = 0 := by
      have := abs_le.mp (he 0)
      omega
    apply zero_of_tail h0
    exact hb _ (fun i => he i.succ) (by omega) ⟨z, by omega⟩

theorem good_of_cube {K r : ℕ} (hK : 2 ≤ K) (hr : K^3 ≤ r) : Good r K := by
  let k := K - 2
  have hk : k+2 = K := by omega
  have h0 : (0::Sweep.circuit k).length ≤ r := (Sweep.circuit_length k).trans (by rwa [hk])
  clear hr
  induction r, h0 using Nat.le_induction with
  | base => rw [← hk]; exact good_initial k
  | succ r hr ih => exact good_succ ih

end Gap963.Oz
