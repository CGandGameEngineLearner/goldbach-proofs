import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U24
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger025 for the common LinnikFiveUnconditional environment.

/- PierAverage -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable [Nonempty I] [Nonempty J] {a : I → ℤ} {c : J → ℤ}

lemma edge_thin (he : 0 ≤ ε) (ha : Thin S k ε a) (hb : Thin S k ε c) (e : Node × Node) :
    (𝔼 u, 𝔼 v, energy k (edge S (points a c u v) e)) ≤ ε := by
  by_cases h : e.1 = e.2
  · simpa only [edge,h,ne_eq,not_true_eq_false,false_and,filter_false,energy,sum_empty,
      mul_zero,exp_zero,sub_self,expect_const univ_nonempty] using he
  simpa only [edge,ne_eq,h,not_false_eq_true,true_and,marks] using pair_thin ha hb _ _ h

abbrev pairs := Fintype.card (Node × Node)

lemma energy_mean (he : 0 ≤ ε) (ha : Thin S (k*pairs) ε a) (hb : Thin S (k*pairs) ε c) :
    (𝔼 u, 𝔼 v, energy k (hits S (points a c u v))) ≤ pairs*ε := by
  refine le_trans (expect_le_expect fun u _ =>
    expect_le_expect fun v _ => energy_hits S (points a c u v) k) ?_
  simp only [expect_sum_comm]
  refine (sum_le_sum fun e _ => edge_thin he ha hb e).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

omit [Nonempty I] [Nonempty J] in
lemma energy_sq (k : ℕ) (S : Finset ℕ) :
    energy k S ^ 2 ≤ energy (2*k) S := by
  have h := energy_nn k S
  unfold energy at *
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,two_mul,exp_add]
  linarith only [h]

omit [Nonempty I] [Nonempty J] in
lemma gain_sq (S : Finset ℕ) (s : I → ℤ) :
    (gain S s+1)^2 = energy (2*(2*Fintype.card I)) (hits S s)+1 := by
  simp only [gain,energy,sub_add_cancel,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_assoc (2:ℝ) (2*_) _,two_mul (_*_ : ℝ),exp_add,sq]


end
end Linnik2.Pier

end

/- PierOuter -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma beyond (hS : Outside n.factorial S) (hp : p ∈ S) : n < p :=
  lt_of_not_ge fun he => clear_factor (hS _ hp).1.pos he hS hp (dvd_refl _)

lemma slip_sum (hn : 0 < n) (hS : Outside n.factorial S) (k : ℕ) :
    ∑ p ∈ S, slip k p ≤ (k:ℝ)^2 * (n:ℝ)⁻¹ := by
  let b := ∑ p ∈ S, p
  have h : S ⊆ Ico (n+1) (n+b+1) := fun p hp => by
    have e : p ≤ b := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hp
    exact mem_Ico.mpr ⟨beyond hS hp,by omega⟩
  simp only [slip,mul_pow,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _).trans
    ((window_sq hn b).trans (sub_le_self _ (by positivity)))

lemma outer_outside (n N : ℕ) : Outside n.factorial (Ram.extra (wheel n.factorial) N) := by
  rw [outer]
  intro p hp
  obtain ⟨h,hd⟩ := mem_filter.mp hp
  have ht := Nat.prime_of_mem_primeFactors h
  have he : p ≠ 2 := fun h => hd (h.symm ▸ (dvd_mul_right 2 _))
  exact ⟨ht,lt_of_le_of_ne ht.two_le (Ne.symm he),fun he => hd (dvd_mul_of_dvd_right he _)⟩

lemma tolls_add (s : I → ℤ) (N : ℕ) (hW : 0 < W) :
    tolls (hits N.primeFactors s) ≤ tolls W.primeFactors + tolls (hits (Ram.extra W N) s) := by
  have h₀ : hits N.primeFactors s ⊆ W.primeFactors ∪ hits (Ram.extra W N) s := by
    rw [outer]
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    by_cases h : p ∣ W
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ha,h,hW.ne'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hb⟩)
  refine (sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ => by positivity :
      ∀ p ∈ _, p ∉ hits N.primeFactors s → 0 ≤ (p:ℝ)⁻¹)).trans ?_
  have hd : Disjoint W.primeFactors (hits (Ram.extra W N) s) := by
    rw [outer]
    exact disjoint_left.mpr fun p hp hp' => (mem_filter.mp (mem_filter.mp hp').1).2
      (Nat.dvd_of_mem_primeFactors hp)
  exact (sum_union hd).le


end
end Linnik2.Pier

end

/- PierOffset -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

open Skew.Band.Mean

abbrev rays (d h X : ℕ) := beam (span d X) d h

def panel (d h b j X : ℕ) (F : (Node → ℤ) → ℝ) :=
  𝔼 u, 𝔼 v, F (points (rays d h X) (rays b j X) u v)

lemma panel_mono (d h b j X : ℕ) {F G : (Node → ℤ) → ℝ} (hfg : ∀ s, F s ≤ G s) :
    panel d h b j X F ≤ panel d h b j X G :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ => hfg _

theorem panel_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, ∀ᶠ X : ℕ in atTop,
      panel d h b j X (fun s => energy k (hits (Ram.extra (wheel n.factorial) N) s)) ≤ ε := by
  have hP : 0 < pairs := Fintype.card_pos
  let δ := ε/(pairs:ℝ)
  have hδ : 0 < δ := div_pos he (Nat.cast_pos.mpr hP)
  filter_upwards [spoke_small hh hd (Nat.mul_pos hk hP) hδ,
    spoke_small hj hb (Nat.mul_pos hk hP) hδ] with n hn hn'
  intro N
  let S := Ram.extra (wheel n.factorial) N
  have hc (M : ℕ) (hm : S.card + 1 ≤ M) : S.card ≤ M^3 :=
    le_trans (by omega : S.card ≤ M) (Nat.le_self_pow (by decide) _)
  filter_upwards [(span_grows hd).eventually hn,(span_grows hb).eventually hn',
    (span_grows hd).eventually_ge_atTop (S.card+1),
    (span_grows hb).eventually_ge_atTop (S.card+1)] with X hX ht hx hy
  let : NeZero (span d X) := ⟨by omega⟩
  let : NeZero (span b X) := ⟨by omega⟩
  exact (energy_mean hδ.le (hX _ (outer_outside n N) (hc _ hx))
    (ht _ (outer_outside n N) (hc _ hy))).trans_eq (mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr hP.ne'))


end
end Linnik2.Pier

end

/- PierHead -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

lemma head_point (N : ℕ) (hW : 0 < W) (s : Node → ℤ) :
    (gain N.primeFactors s + 1)^2 ≤
      exp ((↑(2*(2*Fintype.card Node):ℕ):ℝ) * tolls W.primeFactors) *
        (energy (2*(2*Fintype.card Node)) (hits (Ram.extra W N) s) + 1) := by
  rw [gain_sq,energy,sub_add_cancel,energy,sub_add_cancel,←exp_add,←mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (tolls_add s N hW) (Nat.cast_nonneg _)

lemma panel_affine [NeZero (span d X)] [NeZero (span b X)] (h j : ℕ)
    (hY : ∀ s, Y s ≤ A + B*Z s) :
    panel d h b j X Y ≤ A + B*panel d h b j X Z := by
  refine (panel_mono _ _ _ _ _ hY).trans ?_
  simp only [panel,expect_add_distrib,expect_const univ_nonempty,←mul_expect,le_refl]

theorem head_bound (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ᶠ X : ℕ in atTop,
      panel d h b j X (fun s => (gain N.primeFactors s+1)^2) ≤ C := by
  let k := 2*(2*Fintype.card Node)
  have hk : 0 < k := by unfold k;positivity
  obtain ⟨n,hn⟩ := (panel_small hd hh hb hj hk zero_lt_one).exists
  let W := wheel n.factorial
  let A := exp ((k:ℝ)*tolls W.primeFactors)
  have ha : 0 < A := exp_pos _
  refine ⟨A+A,by positivity,fun N => ?_⟩
  filter_upwards [hn N,(span_grows hd).eventually_ge_atTop 1,
    (span_grows hb).eventually_ge_atTop 1] with X hx hm hm'
  let : NeZero (span d X) := ⟨by omega⟩
  let : NeZero (span b X) := ⟨by omega⟩
  have he (s : Node → ℤ) : (gain N.primeFactors s+1)^2 ≤
      A + A * energy k (hits (Ram.extra W N) s) := by
    rw [add_comm A,←mul_add_one]
    exact head_point N (wheel_pos (Nat.factorial_pos n)) s
  exact (panel_affine h j he).trans (add_le_add_right (mul_le_of_le_one_right ha.le hx) A)


end
end Linnik2.Pier

end

/- PierTail -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

lemma tail_point (hn : 0 < n) (N : ℕ) (s : Node → ℤ) :
    recoil (Ram.extra (wheel n.factorial) N) s ^ 2 ≤
      2*((Fintype.card Node:ℝ)^2 * (n:ℝ)⁻¹)^2 +
      2 * energy (2*(2*Fintype.card Node)) (hits (Ram.extra (wheel n.factorial) N) s) := by
  let T := Ram.extra (wheel n.factorial) N
  let k := Fintype.card Node
  have he := pow_le_pow_left₀ (sum_nonneg fun _ _ => slip_nn ..)
    (slip_sum hn (outer_outside n N) k) 2
  change ( (∑ p ∈ T, slip k p) + energy (2*k) (hits T s)) ^ 2 ≤ _
  linarith only [he,energy_sq (2*k) (hits T s),
    sq_nonneg ((∑ p ∈ T, slip k p) - energy (2*k) (hits T s))]

theorem tail_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, ∀ᶠ X : ℕ in atTop,
      panel d h b j X (fun s => recoil (Ram.extra (wheel n.factorial) N) s ^ 2) ≤ ε := by
  let k := Fintype.card Node
  have ht : Tendsto (fun n : ℕ => 2*((k:ℝ)^2 * (n:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((k:ℝ)^2)).pow 2).const_mul 2
  filter_upwards [panel_small hd hh hb hj (by positivity : 0 < 2*(2*Fintype.card Node))
    (by positivity : 0 < ε/4),ht.eventually (ge_mem_nhds (half_pos he)),
    eventually_ge_atTop 1] with n hn hl hn'
  intro N
  filter_upwards [hn N,(span_grows hd).eventually_ge_atTop 1,
    (span_grows hb).eventually_ge_atTop 1] with X hx hm hm'
  let : NeZero (span d X) := ⟨by omega⟩
  let : NeZero (span b X) := ⟨by omega⟩
  have h₀ := panel_affine (X:=X) (d:=d) (b:=b) h j (tail_point hn' N)
  change 2*((Fintype.card Node:ℝ)^2 * (n:ℝ)⁻¹)^2 ≤ ε/2 at hl
  linarith only [h₀,hx,hl]


end
end Linnik2.Pier

end

/- PierSmall -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

lemma panel_tangent (d h b j X : ℕ) (Y Z : (Node → ℤ) → ℝ) (A : ℝ) :
    2*A*panel d h b j X (fun s => Y s*Z s) ≤ A^2 * panel d h b j X (fun s => Y s^2)
      + panel d h b j X (fun s => Z s^2) := by
  simp only [panel,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun u _ => expect_le_expect fun v _ => ?_
  let s := points (rays d h X) (rays b j X) u v
  linarith only [sq_nonneg (A*Y s - Z s)]

theorem fee_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, ∀ᶠ X : ℕ in atTop,
      panel d h b j X (fee (wheel n.factorial) N) ≤ ε := by
  obtain ⟨C,hC,ho⟩ := head_bound hd hh hb hj
  let A := ε/C
  have ha : 0 < A := by unfold A;positivity
  filter_upwards [tail_small hd hh hb hj (by positivity : 0 < A*ε)] with n hn
  intro N
  let W := wheel n.factorial
  filter_upwards [hn N,ho W] with X hx hx'
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  refine (panel_tangent _ _ _ _ _ (fun s => gain W.primeFactors s + 1)
    (recoil (Ram.extra W N)) A).trans ?_
  have e : A^2*C = A*ε := by rw [sq,mul_assoc,show A*C = ε from div_mul_cancel₀ _ hC.ne']
  linarith only [hx,mul_le_mul_of_nonneg_left hx' (sq_nonneg A),e]


end
end Linnik2.Pier

end

/- PierSigns -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

abbrev Pair := Bool × Bool
abbrev Form := Pair → Bool

def weigh (r : Bool) : ℝ := if r then 1 else -1
def sign (t : Form) := ∏ e, weigh (t e)
def select (W N : ℕ) (r : Bool) := if r then N else W

def assign (W M N : ℕ) (t : Form) (e : Node) : ℕ :=
  match e.2 with
  | none => M
  | some j => select W N (t (e.1,j))

def multiple (W M N : ℕ) (s : Node → ℤ) (x : ℤ) :=
  (∏ i, stamp M (x+s (i,none))) *
    ∏ e : Pair, (stamp N (x+s (e.1,some e.2)) - stamp W (x+s (e.1,some e.2)))

lemma sign_eq : ∑ t, sign t = 0 := by
  have h := Fintype.prod_sum (fun _ : Pair => fun v : Bool => weigh v)
  simpa [Fintype.sum_bool,weigh,sign] using h.symm

lemma sign_abs (t : Form) : |sign t| = 1 := by
  rw [sign,abs_prod]
  have h (v : Bool) : |weigh v| = 1 := by cases v <;> simp [weigh]
  simp only [h,prod_const_one]

lemma sign_term (W N : ℕ) (x : ℤ) :
    stamp N x - stamp W x = ∑ r, weigh r * stamp (select W N r) x := by
  simp [weigh,select,sub_eq_add_neg]

lemma assign_eq (W M N : ℕ) (s : Node → ℤ) (x : ℤ) (t : Form) :
    (∏ i, stamp M (x+s (i,none))) *
      (∏ e : Pair, stamp (select W N (t e)) (x+s (e.1,some e.2))) =
      ∏ e, stamp (assign W M N t e) (x+s e) := by
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_option,assign,prod_mul_distrib]

lemma sign_expand (W M N : ℕ) (s : Node → ℤ) (F : ℤ → ℝ) (x : ℤ) :
    F x * multiple W M N s x = ∑ t, sign t * frame F (assign W M N t) s x := by
  simp_rw [multiple,sign_term W N]
  rw [Fintype.prod_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib,frame,←assign_eq,sign]
  ring


end
end Linnik2.Pier

end

/- PierCancel -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

variable {M : ℕ} [NeZero X] [NeZero W]

omit [NeZero W] in
lemma cancel_mean (s : Node → ℤ) (F : ℤ → ℝ) (M N : ℕ) :
    Ram.avg X (fun x => F x * multiple W M N s x) =
      ∑ t, sign t * (Ram.avg X (frame F (assign W M N t) s) -
        Ram.avg W (frame F (fun _ => W) s)) := by
  simp only [mul_sub,sum_sub_distrib,←sum_mul,sign_eq,zero_mul,sub_zero]
  simp only [to_expect (X:=X),sign_expand,expect_sum_comm,←mul_expect]

lemma multiple_bound (hF : Ram.Cycle W F) (hf : ∀ x, |F x| ≤ 1)
    (hw : W ∣ M) (hm : M ∣ N) (hx : N ∣ X) (s : Node → ℤ) :
    |Ram.avg X (fun x => F x * multiple W M N s x)| ≤
      (Fintype.card Form:ℝ) * fee W N s := by
  have ht (t : Form) (e : Node) : W ∣ assign W M N t e ∧ assign W M N t e ∣ N := by
    rcases e with ⟨i,_|j⟩
    · exact ⟨hw,hm⟩
    · unfold assign select
      simp only
      split <;> exact ⟨by first | exact hw.trans hm | exact dvd_refl _,
        by first | exact hw.trans hm | exact dvd_refl _⟩
  rw [cancel_mean s]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h (t : Form) := frame_error hF hf (hw.trans hm) hx
    (fun e => (ht t e).1) (fun e => (ht t e).2) s
  simp only [abs_mul,sign_abs,one_mul]
  refine (sum_le_sum fun t _ => h t).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]


end
end Linnik2.Pier

end

/- PierVeil -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

def veil (g : ZMod X → ℝ) (s : Node → ℤ) (x : ℤ) :=
  ∏ e : Pair, g (((x+s (e.1,some e.2)):ℤ):ZMod X)

lemma int_inv (hg : Invariant W g) : Ram.Cycle W (fun x : ℤ => g x) := by
  intro x y h
  have hd : (W:ℤ) ∣ x-y := by rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  obtain ⟨z,hz⟩ := hd
  change g (x:ZMod X) = g (y:ZMod X)
  rw [show x = y + W*z from by linarith only [hz],Int.cast_add,Int.cast_mul,Int.cast_natCast]
  exact hg _ _

lemma veil_cycle (hg : Invariant W g) (s : Node → ℤ) : Ram.Cycle W (veil g s) := by
  intro x y h
  refine prod_congr rfl fun i _ => int_inv hg (x:=x+s (i.1,some i.2))
    (y:=y+s (i.1,some i.2)) ?_
  rw [Int.cast_add,Int.cast_add,h]

lemma veil_norm (hg : ∀ x, |g x| ≤ 1) (s : Node → ℤ) (x : ℤ) : |veil g s x| ≤ 1 := by
  rw [veil,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hg _)

def window (w f : ZMod X → ℝ) (s : Node → ℤ) (x : ZMod X) :=
  (∏ i, w (x+ ↑(s (i,none)))) * ∏ e : Pair, f (x+ ↑(s (e.1,some e.2)))

lemma window_eq [NeZero X] (hw : wheel q.factorial ∣ X) (hm : wheel m.factorial ∣ X)
    (hn : wheel n.factorial ∣ X) (g : ZMod X → ℝ) (s : Node → ℤ) (x : ZMod X) :
    window (wheelRaw m X) (g * (wheelRaw n X-wheelRaw q X)) s x =
      veil g s x.val * multiple (wheel q.factorial) (wheel m.factorial) (wheel n.factorial) s x.val := by
  simp only [window,Pi.mul_apply,Pi.sub_apply,veil,multiple,Int.cast_add,Int.cast_natCast,
    ZMod.natCast_zmod_val,reduce_stamp hw,reduce_stamp hm,reduce_stamp hn,prod_mul_distrib]
  ring


end
end Linnik2.Pier

end

/- PierWindow -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

lemma window_le [NeZero X] (h₀ : q ≤ m) (h₁ : m ≤ n) (hn : wheel n.factorial ∣ X)
    (hg : Invariant (wheel q.factorial) g) (hg' : ∀ x, |g x| ≤ 1) (s : Node → ℤ) :
    (𝔼 x, window (wheelRaw m X) (g*(wheelRaw n X-wheelRaw q X)) s x) ≤
      (Fintype.card Form:ℝ) * fee (wheel q.factorial) (wheel n.factorial) s := by
  let : NeZero (wheel q.factorial) := ⟨(wheel_pos (Nat.factorial_pos q)).ne'⟩
  have hm := (wheel_chain h₁).trans hn
  simp_rw [window_eq ((wheel_chain h₀).trans hm) hm hn g]
  have he := multiple_bound (veil_cycle hg s) (veil_norm hg' s)
    (wheel_chain h₀) (wheel_chain h₁) hn s
  rw [to_expect] at he
  exact (le_abs_self _).trans he

theorem window_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ g : ZMod X → ℝ,
        Invariant (wheel q.factorial) g → (∀ x, |g x| ≤ 1) →
        panel d h b j X (fun s =>
          𝔼 x, window (wheelRaw m X) (g*(wheelRaw n X-wheelRaw q X)) s x) ≤ ε := by
  have hD : 0 < (Fintype.card Form:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [fee_small hd hh hb hj (div_pos he hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq (wheel n.factorial)] with X hx
  intro _ hn g hg hg'
  refine (panel_mono _ _ _ _ _ (window_le h₀ h₁ hn hg hg')).trans ?_
  simp only [panel,←mul_expect]
  exact (le_div_iff₀' hD).mp hx


end
end Linnik2.Pier

end

/- QuayTwice -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

lemma square_bool (f : I → ℝ) : (𝔼 i, f i)^2 = 𝔼 t : Bool → I, ∏ k, f (t k) := by
  have h := Fintype.prod_sum (fun _ : Bool => f)
  rw [Fintype.prod_bool] at h
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,div_pow]
  rw [sq,h]

omit [AddCommGroup G] in
lemma pair_cut {U : G → ℝ} (hw : ∀ x, 0 ≤ W₀ x) (hm : (𝔼 x, W₀ x) = 1)
    (hv : ∀ x, |v x| ≤ 1) :
    (𝔼 x, W₀ x * v x * U x)^2 ≤ 𝔼 x, W₀ x * U x ^ 2 := by
  have he := Model.weighted W₀ (v*U)
  simp only [Model.pair,Pi.mul_apply,abs_of_nonneg (hw _),hm,one_mul] at he
  simp_rw [mul_assoc]
  refine he.trans (expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x))
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hv x) 2)

def inner (a : I → G) (c : J → G) (T₀ u : G → ℝ) (i : I) (x : G) :=
  𝔼 j, T₀ (x-a i-c j)*u (x-c j)

def wrap (a : I → G) (c : J → G) (T₀ W₀ u v : G → ℝ) :=
  𝔼 i, 𝔼 x, W₀ (x-a i) * v (x-a i) * inner a c T₀ u i x

lemma wrap_sq (hw : ∀ x, 0 ≤ W₀ x) (hm : (𝔼 x, W₀ x) = 1)
    (hv : ∀ x, |v x| ≤ 1) (a : I → G) (c : J → G) (T₀ u : G → ℝ) :
    wrap a c T₀ W₀ u v ^ 2 ≤ 𝔼 i, 𝔼 x, W₀ (x-a i) * inner a c T₀ u i x ^ 2 := by
  refine (Model.sq_avg _).trans (expect_le_expect fun i _ => ?_)
  have he : (𝔼 x, W₀ (x-a i)) = 1 := by
    simp only [sub_eq_add_neg,mean_shift,hm]
  exact pair_cut (fun x => hw (x-a i)) he (fun x => hv (x-a i))


end
end Linnik2.Pier

end

/- QuayOpen -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

def column (a : I → G) (c : J → G) (T₀ W₀ : G → ℝ) (x : G)
    (t : Bool → J) (i : I) :=
  W₀ (x-a i) * ∏ j, T₀ (x-a i-c (t j))

def topRow (c : J → G) (u : G → ℝ) (x : G) (t : Bool → J) :=
  ∏ j, u (x-c (t j))

lemma unfold_sq (a : I → G) (c : J → G) (T₀ W₀ u : G → ℝ) :
    (𝔼 i, 𝔼 x, W₀ (x-a i) * inner a c T₀ u i x ^ 2) =
      𝔼 x, 𝔼 t, topRow c u x t * 𝔼 i, column a c T₀ W₀ x t i := by
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  simp only [inner,square_bool,prod_mul_distrib,mul_expect,topRow,column]
  rw [expect_comm]
  exact expect_congr rfl fun t _ => expect_congr rfl fun i _ => by ring

lemma wrap_eq (a : I → G) (c : J → G) (T₀ W₀ u v : G → ℝ) :
    Model.pair T₀ (shift a u * shift c (W₀*v)) = wrap a c T₀ W₀ u v := by
  simp only [Model.pair,Pi.mul_apply,shift_at,expect_mul_expect,wrap,inner]
  simp only [mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm,expect_comm (f:=fun x j => W₀ (x-a i)*v (x-a i)*
    (T₀ (x-a i-c j)*u (x-c j)))]
  refine expect_congr rfl fun j _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (a i + c j)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [show x+(a i+c j)-a i = x+c j by abel,
    show x+(a i+c j)-c j = x+a i by abel,add_sub_cancel_right]
  ring


end
end Linnik2.Pier

end

/- QuayColumns -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

omit [Fintype J] [Fintype G] in
lemma topRow_bound (hu : ∀ x, |u x| ≤ 1) (c : J → G) (x : G) (t : Bool → J) :
    |topRow c u x t| ≤ 1 := by
  rw [topRow,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hu _

omit [Fintype J] [Fintype G] in
lemma column_sq (hu : ∀ x, |u x| ≤ 1) (a : I → G) (c : J → G)
    (T₀ W₀ : G → ℝ) (x : G) (t : Bool → J) :
    (topRow c u x t * (𝔼 i, column a c T₀ W₀ x t i)) ^ 2 ≤
      𝔼 r : Bool → I, ∏ k, column a c T₀ W₀ x t (r k) := by
  rw [mul_pow,←square_bool (column a c T₀ W₀ x t)]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (topRow_bound hu c x t) 2

def planks (a : I → G) (c : J → G) (T₀ W₀ : G → ℝ)
    (r : Bool → I) (t : Bool → J) (x : G) :=
  ∏ k, column a c T₀ W₀ x t (r k)

lemma wrap_four (hw : ∀ x, 0 ≤ W₀ x) (hm : (𝔼 x, W₀ x) = 1)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1) (a : I → G) (c : J → G)
    (T₀ : G → ℝ) :
    Model.pair T₀ (shift a u * shift c (W₀*v)) ^ 4 ≤
      𝔼 r, 𝔼 t, 𝔼 x, planks a c T₀ W₀ r t x := by
  have he := wrap_sq hw hm hv a c T₀ u
  rw [unfold_sq] at he
  rw [wrap_eq,show 4=2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he 2).trans ?_
  have hi (x : G) : (𝔼 t, topRow c u x t * 𝔼 i, column a c T₀ W₀ x t i) ^ 2 ≤
      𝔼 t, 𝔼 r, planks a c T₀ W₀ r t x :=
    (Model.sq_avg _).trans (expect_le_expect fun t _ => column_sq hu a c T₀ W₀ x t)
  refine (Model.sq_avg _).trans ((expect_le_expect fun x _ => hi x).trans ?_)
  rw [expect_comm,expect_comm (f:=fun r t => 𝔼 x, planks a c T₀ W₀ r t x)]
  exact expect_le_expect fun t _ => (expect_comm ..).le


end
end Linnik2.Pier

end

/- QuayWindow -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

open Skew.Band.Mean

lemma planks_window (d h b j X : ℕ) (g z : ZMod X → ℝ)
    (r : Bool → Fin (span d X)) (t : Bool → Fin (span b X)) (x : ZMod X) :
    planks (ray X d h) (ray X b j) g z r t x =
      window z g (points (rays d h X) (rays b j X) r t) x := by
  simp only [planks,column,window,points,branch,sub_zero,Int.cast_neg,Int.cast_sub,
    rays,beam,Int.cast_natCast,ray,prod_mul_distrib,Fintype.prod_prod_type]
  simp only [sub_eq_add_neg,add_assoc]

variable {χ : ZMod X → ℝ}

lemma masked_four [NeZero X] (hw : wheel m.factorial ∣ X)
    (hu : ∀ x, |f x| ≤ 1) (hv : ∀ x, |g x| ≤ 1) (d h b j : ℕ) (T₀ : ZMod X → ℝ) :
    Model.pair T₀ (shift (ray X d h) f * shift (ray X b j) (wheelRaw m X*g)) ^ 4 ≤
      panel d h b j X (fun s => 𝔼 x, window (wheelRaw m X) T₀ s x) := by
  simpa only [panel,planks_window] using
    wrap_four (raw_nn m X) (raw_mean hw) hu hv (ray X d h) (ray X b j) T₀

theorem masked_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ χ : ZMod X → ℝ,
      Invariant (wheel q.factorial) χ → (∀ x, |χ x| ≤ 1) →
      ∀ f g : ZMod X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |Model.pair (χ*(wheelRaw n X-wheelRaw q X))
        (shift (ray X d h) f * shift (ray X b j) (wheelRaw m X*g))| ≤ ε := by
  filter_upwards [window_small hd hh hb hj (pow_pos he 4)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq m n h₀ h₁] with X hx
  intro _ hn χ hi hχ f g hf hg
  have hw := (wheel_chain h₁).trans hn
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) he.le
  rw [Even.pow_abs (by decide : Even 4)]
  exact (masked_four hw hf hg ..).trans (hx hn χ hi hχ)


end
end Linnik2.Pier

end

/- QuayMass -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

variable {χ : ZMod X → ℝ}

theorem masked_mass (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ χ : ZMod X → ℝ,
      Invariant (wheel q.factorial) χ → (∀ x, |χ x| ≤ 1) →
      ∀ f ∈ Cube (ZMod X) D,
      Model.mass (wheelRaw m X * shift (-(ray X d h))
        (χ * (wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) ≤ ε := by
  filter_upwards [masked_small hb hj hd hh (div_pos he hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq m n h₀ h₁] with X hx
  intro _ hn χ hi hχ f hf
  rw [←one_mul (Model.mass _)]
  refine l1 zero_le_one fun g hg => ?_
  have hf' : ∀ x, |(D⁻¹ • f) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hf _)
  have he' := hx hn χ hi hχ _ _ hf' (cube.mp hg)
  simp only [Model.pair,Pi.mul_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    mul_assoc,mul_left_comm _ D⁻¹,←mul_expect,abs_mul,abs_of_pos (inv_pos.mpr hD)] at he'
  have hd' := (inv_mul_le_iff₀ hD).mp he'
  rw [mul_div_cancel₀ _ hD.ne'] at hd'
  rw [show Model.pair g (wheelRaw m X * shift (-(ray X d h))
      (χ * (wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) =
      Model.pair (wheelRaw m X*g) (shift (-(ray X d h))
        (χ * (wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) from
        expect_congr rfl fun x _ => by simp only [Pi.mul_apply];ring,
    pair_adj,neg_neg]
  simpa only [Model.pair,Pi.mul_apply,mul_assoc] using hd'


end
end Linnik2.Pier

end

/- QuayPack -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

open Skew.Band.Mean

def series (b : ℕ) (α : J → ℕ) (χ y : J → ZMod X → ℝ) :=
  ∑ i, χ i * shift (ray X b (α i)) (y i)

lemma pack_shade {s i : ℕ} {Q : Resolution s} [NeZero (span Q.stage.factorial X)]
    (hf : Q.has (k+1) f) (hg : Shade i g) (hw : i ≤ q) :
    ∃ χ y : Option (Table (k+1) Q.count) → ZMod X → ℝ,
      (∀ t, Invariant (wheel q.factorial) (χ t)) ∧ (∀ t x, |χ t x| ≤ 1) ∧
      (∀ t, y t ∈ Cube (ZMod X) (1+Q.radius)) ∧
      1 + shadeOff f g = series Q.stage.factorial (Q.directions k) χ y := by
  obtain ⟨F,hF,rfl⟩ := hf
  let χ : Option (Table (k+1) Q.count) → ZMod X → ℝ :=
    fun t => match t with
    | none => 1
    | some _ => 1-g
  let y : Option (Table (k+1) Q.count) → ZMod X → ℝ :=
    fun t => match t with
    | none => 1
    | some l => fullTest X Q.stage.factorial (fun a : Fin k => label l a.succ) (F l)
  refine ⟨χ,y,?_,?_,?_,?_⟩
  · rintro (_|l) x z
    · rfl
    exact congrArg (1 - ·) (inv_widen (wheel_chain hw) hg.1 x z)
  · rintro (_|l) x
    · simp [χ]
    simp only [χ,Pi.sub_apply,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr (hg.2 x).2)]
    exact sub_le_self _ (hg.2 x).1
  · rintro (_|l)
    · refine cube.mpr fun z => ?_
      simpa [y] using Q.pos.le
    exact cube.mpr fun x => (fullTest_bound (d:=Q.stage.factorial)
      (fun a : Fin k => label l a.succ) (hF l) x).trans (le_add_of_nonneg_left zero_le_one)
  funext x
  rw [series,Fintype.sum_option,Pi.add_apply,Pi.one_apply,shadeOff,rowSum,sum_mul,
    Pi.add_apply,Finset.sum_apply]
  simp only [y,χ,Pi.mul_apply,Pi.sub_apply,shift_one,Pi.one_apply,one_mul,
    Resolution.directions,packLabel]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [full_head,mul_comm]


end
end Linnik2.Pier

end

/- QuaySeries -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v T₀ W₀ : G → ℝ}

lemma mass_series [NeZero X] (f g : ZMod X → ℝ)
    (χ y : J → ZMod X → ℝ) (α : J → ℕ) (d h b : ℕ) :
    Model.mass (f * shift (-(ray X d h)) (g * series b α χ y)) ≤
      ∑ i, Model.mass (f * shift (-(ray X d h)) (χ i*g * shift (ray X b (α i)) (y i))) := by
  simp only [Model.mass,series,mul_sum,map_sum,Finset.sum_apply,←expect_sum_comm]
  refine expect_le_expect fun x _ => ?_
  simp_rw [mul_left_comm g (χ _),←mul_assoc (χ _) g]
  exact abs_sum_le_sum_abs ..

theorem series_move (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    {α : J → ℕ} (hα : ∀ i, 0 < α i) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ χ y : J → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (χ i)) → (∀ i x, |χ i x| ≤ 1) →
      (∀ i, y i ∈ Cube (ZMod X) D) →
      Model.mass (wheelRaw m X * shift (-(ray X d h))
        ((wheelRaw n X-wheelRaw q X) * series b α χ y)) ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)
  have hp : 0 < δ := by unfold δ;positivity
  filter_upwards [eventually_all.mpr (fun i => masked_mass hd hh hb (hα i) hD hp)] with q hq
  intro m n h₀ h₁
  filter_upwards [eventually_all.mpr (fun i => hq i m n h₀ h₁)] with X hx
  intro _ hn χ y hi hχ hy
  refine (mass_series _ _ _ _ _ _ _ _).trans ((sum_le_sum fun i _ =>
    hx i hn _ (hi i) (hχ i) _ (hy i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))


end
end Linnik2.Pier

end

/- DockMass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def fixedTrace (q d h : ℕ) (V : FieldAt) : FieldAt :=
  fun x => traceRay q d h neutral (V x)

lemma trace_gap (q d h : ℕ) (x : Sample) (V : FieldAt) :
    traceAt d h V x - fixedTrace q d h V x =
      shift (-(ray x.modulus d h)) ((primeBase x-wheelRaw q x.modulus)*(1+V x)) := by
  rw [trace_at,fixedTrace,traceRay,density,color_trivial,one_mul,←map_sub,sub_mul]

theorem FromTrain.freeze (hV : FromTrain 𝒱 s (k+1) V) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ᶠ x in 𝒱,
    Model.mass (wheelRaw m x.modulus * (traceAt d H V x - fixedTrace q d H V x)) ≤ ε := by
  obtain ⟨Q,i,D,_,hf⟩ := hV
  have hb := Nat.factorial_pos Q.stage
  have hu : 0 < 1+Q.radius := add_pos zero_lt_one Q.pos
  have hl := series_move hd hh hb (fun j => (Q.direction_bounds k j).1) hu he
  filter_upwards [hl,eventually_ge_atTop i] with q hq hi
  intro m hm
  have h₀ := o.on_ring (P₀:=fun n X [_] => ∀ χ y :
      Option (Table (k+1) Q.count) → ZMod X → ℝ,
      (∀ j, Invariant (wheel q.factorial) (χ j)) → (∀ j z, |χ j z| ≤ 1) →
      (∀ j, y j ∈ Cube (ZMod X) (1+Q.radius)) →
      Model.mass (wheelRaw m X * shift (-(ray X d H))
        ((wheelRaw n X-wheelRaw q X) * series Q.stage.factorial (Q.directions k) χ y)) ≤ ε)
      ((eventually_ge_atTop m).mono fun n hn => hq m n hm hn)
  filter_upwards [h₀.filter_mono hv,hf,(o.span hb).filter_mono hv] with x hx hy hs
  obtain ⟨u,z,hu,_,hz,heq⟩ := hy
  let : NeZero (span Q.stage.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,y,h₁,h₂,h₃,h₄⟩ := pack_shade hu hz hi
  rw [trace_gap,heq,h₄]
  exact hx f y h₁ h₂ h₃


end
end Linnik2.Cubes.Full.Half

end

/- DockFifth -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma dock_point {x y z : ℝ} (hr : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hd : 0 < D) {w : ℝ} (hw : |w| ≤ D*(x+z)) :
    R * (y^2*w^2) ≤ R^4*|w| + y^5 + (2*D)^5*(x^5+z^5) := by
  have h₀ : |w|^5 ≤ (2*D)^5*(x^5+z^5) := by
    let b := max x z
    have hb : |w| ≤ 2*D*b := by
      have h := mul_le_mul_of_nonneg_left (add_le_add (le_max_left x z) (le_max_right x z)) hd.le
      unfold b
      linarith only [hw,h]
    have hh : b^5 ≤ x^5+z^5 := by
      unfold b
      rcases le_total x z with h|h
      · rw [max_eq_right h];exact le_add_of_nonneg_left (pow_nonneg hx _)
      rw [max_eq_left h];exact le_add_of_nonneg_right (pow_nonneg hz _)
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 5).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  by_cases h : R ≤ |w| ∨ R ≤ y
  · have he := (le_div_iff₀ hr).mp (two_five hr (abs_nonneg w) hy h)
    rw [sq_abs,mul_comm _ R] at he
    linarith only [he,h₀,show 0 ≤ R^4*|w| by positivity]
  · push Not at h
    have he : R*(y^2*(|w| * |w|)) ≤ R*(R^2*(R*|w|)) := by
      gcongr
      · exact h.2.le
      · exact h.1.le
    rw [←sq,sq_abs] at he
    linarith only [he,pow_nonneg hy 5,show 0 ≤ (2*D)^5*(x^5+z^5) by positivity]


end
end Linnik2.Cubes.Full.Half

end

/- DockSquare -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {w₀ b₀ y v : ZMod X → ℝ}

lemma dock_average [NeZero X] {a : J → ZMod X}
    (hi : Rated a w₀ b₀ y v C) (hD : 0 < D)
    (hr : 0 < R) (hR : C+(2*D)^5*(C+C) ≤ R*ε/2)
    (hf : ∀ x, |f x| ≤ D*(shift (-a) w₀ x+v x))
    (he : Model.mass (b₀*f) ≤ R*ε/(2*R^4)) :
    wsize (b₀*y^2) f ≤ ε := by
  have ht : R*wsize (b₀*y^2) f ≤ R^4*Model.mass (b₀*f) +
      pair b₀ (y^5) + (2*D)^5*(pair b₀ ((shift (-a) w₀)^5) + pair b₀ (v^5)) := by
    simp only [wsize,Model.mass,Model.pair,Pi.mul_apply,Pi.pow_apply,abs_mul,
      abs_of_nonneg (hi.right _),mul_expect,←expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (dock_point hr
      (shift_positive (-a) hi.left x) (hi.first x) (hi.comp x) hD (hf x)) (hi.right x)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [ht,hR,hi.terrain,(le_div_iff₀ (by positivity : 0 < 2*R^4)).mp he,
    mul_le_mul_of_nonneg_left (add_le_add hi.opposed hi.extra) (show 0 ≤ (2*D)^5 by positivity)]

lemma trace_compare (q d h : ℕ) (x : Sample) (hV : ∀ y, |V x y| ≤ D) (z : x.Space) :
    |(traceAt d h V x - fixedTrace q d h V x) z| ≤
      (1+D)*(ground d h x z + terrain q x.modulus d h z) := by
  have hf : (1+V x) ∈ Cube x.Space (1+D) := by
    refine cube.mpr fun y => ?_
    rw [Pi.add_apply,Pi.one_apply]
    exact (abs_add_le ..).trans (by rw [abs_one];exact add_le_add_right (hV _) _)
  rw [Pi.sub_apply,trace_at,fixedTrace,traceRay,density,color_trivial,one_mul]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (shift_scaled _ (raw_nn _ _) hf z) (shift_scaled _ (raw_nn _ _) hf z)).trans_eq
    (by rw [←add_mul,mul_comm];rfl)


end
end Linnik2.Cubes.Full.Half

end

/- DockFixed -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma FromTrain.cube (hV : FromTrain 𝒱 s (k+1) V) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x in 𝒱, ∀ z, |V x z| ≤ D := by
  obtain ⟨_,_,D,hD,h⟩ := hV
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨_,_,_,hu,hz,he⟩ := hx
  rw [he]
  exact hz.bound hu

theorem FromTrain.square_change (hV : FromTrain 𝒱 s (k+1) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (ht : 0 < t) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
      wsize (wPair m i t j x) (traceAt d H V x - fixedTrace q d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.find_rates hd hh ht hj
  obtain ⟨D,hD,hu⟩ := hV.cube
  let R := 2*(C+(2*(1+D))^5*(C+C))/ε
  have hr : 0 < R := by unfold R;positivity
  have hR : C+(2*(1+D))^5*(C+C) ≤ R*ε/2 := by
    unfold R
    rw [div_mul_cancel₀ _ he.ne',mul_div_cancel_left₀ _ (by norm_num)]
  filter_upwards [hV.freeze hv hd hh (show 0 < R*ε/(2*R^4) by positivity)] with q hq
  intro m hm i
  filter_upwards [hu,hq m hm,(hc m i q).filter_mono hv] with x hx hy hz
  exact dock_average hz (by positivity) hr hR (trace_compare q d H x hx) hy

lemma dock_add [NeZero X] (hz : ∀ x, 0 ≤ z x) {v : ZMod X → ℝ} :
    wsize z (f-g) ≤ 2*wsize z (f-v) + 2*wsize z (v-g) := by
  simp only [wsize,Pi.sub_apply,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  linarith only [mul_nonneg (hz x) (sq_nonneg (f x - 2*v x + g x))]


end
end Linnik2.Cubes.Full.Half

end

/- DockResult -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

theorem Profile.fixed_train (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < t) (hj : 0 < j) (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < ε) :
    ∃ V : FieldAt, FromTrain 𝒱 s (k+1) V ∧
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
        wsize (wPair m i t j x) (leveled d H Y x - fixedTrace q d H V x) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  obtain ⟨V,hV,h⟩ := hY.uniform_train hd hh ht hj hv hd'
  refine ⟨V,hV,?_⟩
  filter_upwards [hV.square_change hv hd hh ht hj hd'] with q hq
  intro m hm i
  filter_upwards [h m i,hq m hm i] with x hx hx'
  have hz : ∀ z, 0 ≤ wPair m i t j x z := fun z =>
    mul_nonneg (raw_nn m x.modulus z) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two)
    (mul_le_mul_of_nonneg_left hx' zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- TideOrbit -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {a : J → ℤ} [Nonempty J]

def contour (c : ℤ) (a : J → ℤ) (u : I → J) : Option I → ℤ
  | none => c
  | some i => -a (u i)

lemma contour_mark (ha : Thin S k ε a) (c : ℤ) (i : I) (f : Option I)
    (h : some i ≠ f) :
    (𝔼 u, energy k (marks S (contour c a u (some i) - contour c a u f))) ≤ ε := by
  rw [GridCS.resample i]
  refine expect_le univ_nonempty fun u _ => ?_
  have eq (x : J) : contour c a (update u i x) f = contour c a u f := by
    cases f with
    | none => rfl
    | some t =>
      have he : t ≠ i := fun e => h (congrArg some e.symm)
      simp only [contour,update_of_ne he]
  refine le_trans ?_ (ha (-contour c a u f))
  refine le_of_eq (expect_congr rfl fun x _ => congrArg (fun y => energy k (marks S y)) ?_)
  rw [eq,contour,update_self]
  ring

lemma contour_pair (ha : Thin S k ε a) (c : ℤ) (e f : Option I) (h : e ≠ f) :
    (𝔼 u, energy k (marks S (contour c a u e - contour c a u f))) ≤ ε := by
  cases e with
  | some i => exact contour_mark ha c i f h
  | none =>
    cases f with
    | none => contradiction
    | some i =>
      simp_rw [marks_rev S (contour c a _ none)]
      exact contour_mark ha c i _ h.symm

lemma contour_edge (he : 0 ≤ ε) (ha : Thin S k ε a) (c : ℤ) (e : Option I × Option I) :
    (𝔼 u, energy k (edge S (contour c a u) e)) ≤ ε := by
  by_cases h : e.1 = e.2
  · simpa only [edge,h,ne_eq,not_true_eq_false,false_and,filter_false,energy,sum_empty,
      mul_zero,exp_zero,sub_self,expect_const univ_nonempty] using he
  simpa only [edge,ne_eq,h,not_false_eq_true,true_and,marks] using contour_pair ha c _ _ h

abbrev lines (I : Type*) [Fintype I] := Fintype.card (Option I × Option I)

theorem contour_mean (he : 0 ≤ ε) (ha : Thin S (k*lines I) ε a) (c : ℤ) :
    (𝔼 u : I → J, energy k (hits S (contour c a u))) ≤ lines I * ε := by
  refine le_trans (expect_le_expect fun u _ => energy_hits S (contour c a u) k) ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun e _ => contour_edge he ha c e).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]


end
end Linnik2.Pier

end

/- TideFrame -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma frame_up [NeZero X] (hx : N ∣ X) (hn : ∀ i, v i ∣ N) (s : I → ℤ) :
    Ram.avg X (frame (fun _ => 1) v s) ≤ gain N.primeFactors s + 1 := by
  have hc : Ram.Cycle 1 (fun _ => 1) := fun _ _ _ => rfl
  rw [frame_split hc (one_dvd N) hx (fun i => one_dvd _) hn s]
  have h : frame (fun _ => 1) (fun _ => 1) s = (fun _ => 1) := by
    funext x
    simp [frame,stamp]
  have ht : Ram.extra 1 N = N.primeFactors := by
    rw [outer,filter_eq_self]
    exact fun p hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one
  rw [h,Ram.avg_one,one_mul]
  exact (mult_up (outer_good 1 N) v s).trans_eq (by rw [ht])

omit [Fintype J] in
lemma contour_bound [NeZero X] (hx : N ∣ X) (hw : wheel n.factorial ∣ N)
    (hv : wheel m.factorial ∣ N) (c : ℤ) (a : J → ℤ) (u : I → J) :
    (𝔼 x, wheelRaw n X (x+c) * ∏ i, wheelRaw m X (x+((-a (u i) : ℤ) : ZMod X))) ≤
      gain N.primeFactors (contour c a u) + 1 := by
  let v : Option I → ℕ := fun e => match e with
    | none => wheel n.factorial
    | some _ => wheel m.factorial
  have hh : ∀ i, v i ∣ N := by
    rintro (_|i)
    · exact hw
    · exact hv
  refine le_trans ?_ (frame_up hx hh (contour c a u))
  rw [to_expect]
  refine le_of_eq (expect_congr rfl fun x _ => ?_)
  simp only [frame,Fintype.prod_option,one_mul,contour,v,reduce_stamp (hw.trans hx),
    reduce_stamp (hv.trans hx)]


end
end Linnik2.Pier

end

/- TideShift -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma moved_power (m X d h r : ℕ) (x : ZMod X) :
    terrain m X d h x ^ r =
      𝔼 u : Fin r → Fin (span d X), ∏ i, wheelRaw m X
        (x + ((-rays d h X (u i) : ℤ) : ZMod X)) := by
  have he : -ray X d h = fun j => ((-rays d h X j : ℤ) : ZMod X) := by
    funext j
    simp only [ray,Pi.neg_apply,rays,beam,Int.cast_neg,Int.cast_natCast]
  rw [terrain,he]
  exact step_power (fun i => -rays d h X i) _ _ x

theorem shifted_sum [NeZero X] (hx : N ∣ X) (hw : wheel n.factorial ∣ N)
    (hv : wheel m.factorial ∣ N) (c : ℤ) (d h r : ℕ) :
    (𝔼 x, wheelRaw n X (x+c) * terrain m X d h x ^ r) ≤
      𝔼 u : Fin r → Fin (span d X),
        (gain N.primeFactors (contour c (rays d h X) u) + 1) := by
  simp only [moved_power,mul_expect]
  rw [expect_comm]
  exact expect_le_expect fun u _ => contour_bound hx hw hv c _ u


end
end Linnik2.Pier

end

/- TideCost -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma gain_split (k : ℕ) (N : ℕ) (hW : 0 < W) (s : I → ℤ) :
    energy k (hits N.primeFactors s) + 1 ≤
      exp ((k:ℝ) * tolls W.primeFactors) *
        (energy k (hits (Ram.extra W N) s) + 1) := by
  rw [energy,sub_add_cancel,energy,sub_add_cancel,←exp_add,←mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (tolls_add s N hW) (Nat.cast_nonneg _)

theorem contour_cost (hd : 0 < d) (hh : 0 < h) (I : Type*) [Fintype I] :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ c : ℤ,
      (𝔼 u : I → Fin (span d X),
        (gain N.primeFactors (contour c (rays d h X) u) + 1)) ≤ C := by
  let k := 2*Fintype.card (Option I)
  have hp : 0 < k*lines I := Nat.mul_pos
    (Nat.mul_pos (by decide) Fintype.card_pos) Fintype.card_pos
  obtain ⟨n,hn⟩ := (spoke_small hh hd hp zero_lt_one).exists
  let W := wheel n.factorial
  let R := exp ((k:ℝ)*tolls W.primeFactors)
  have hR : 0 < R := exp_pos _
  refine ⟨R*(lines I*1+1),by positivity,fun N => ?_⟩
  let S := Ram.extra W N
  filter_upwards [(span_grows hd).eventually hn,(span_grows hd).eventually_ge_atTop (S.card+1)]
    with X hX ht
  let : NeZero (span d X) := ⟨by omega⟩
  intro c
  have ha := hX S (outer_outside n N) (le_trans (by omega : S.card ≤ span d X)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  unfold gain
  refine le_trans (expect_le_expect fun u _ =>
    gain_split k N (wheel_pos (Nat.factorial_pos n)) (contour c (rays d h X) u)) ?_
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  exact mul_le_mul_of_nonneg_left (add_le_add (contour_mean (I:=I) (k:=k) zero_le_one ha c) le_rfl) hR.le


end
end Linnik2.Pier

end

/- TideUniform -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

def returnTo (v : ZMod X → ℝ) (c : ZMod X) (x : ZMod X) := v (c-x)

theorem moved_moment (hd : 0 < d) (hh : 0 < h) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → wheel m.factorial ∣ X → ∀ c : ZMod X,
      (𝔼 x, returnTo (wheelRaw n X) c x * terrain m X d h x ^ r) ≤ C := by
  obtain ⟨C,hC,hb⟩ := contour_cost hd hh (Fin r)
  refine ⟨C,hC,fun n m => ?_⟩
  let N := wheel (max n m).factorial
  filter_upwards [hb N] with X hX
  intro _ hn hm c
  have hx : N ∣ X := by
    unfold N
    rcases le_total n m with he|he
    · rwa [max_eq_right he]
    · rwa [max_eq_left he]
  let u : ℤ := -((c.val):ℤ)
  have eq (x : ZMod X) : returnTo (wheelRaw n X) c x = wheelRaw n X (x+u) := by
    unfold u
    rw [returnTo,←raw_neg hn,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val,
      neg_sub,sub_eq_add_neg]
  simp_rw [eq]
  refine (shifted_sum hx (wheel_chain (le_max_left _ _)) (wheel_chain (le_max_right _ _))
    u d h r).trans ?_
  convert hX u using 3


end
end Linnik2.Pier

end

/- TideReflect -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

open Linnik2.Sail

lemma return_inv (hf : Invariant W f) (c : ZMod X) : Invariant W (returnTo f c) := by
  intro x y
  simp only [returnTo]
  rw [show c-(x+↑W*y) = c-x+↑W*(-y) by ring,hf]

lemma return_shift (c : ZMod X) (a : I → ZMod X) (b : ZMod X → ℝ) :
    shift a (returnTo b c) = returnTo (shift (-a) b) c := by
  funext x
  rw [returnTo,shift_at,shift_at]
  refine expect_congr rfl fun i _ => ?_
  simp only [returnTo,Pi.neg_apply,sub_eq_add_neg,neg_add,add_assoc]

lemma return_symm [NeZero X] (f g : ZMod X → ℝ) (c : ZMod X) (r : ℕ) :
    pair f ((returnTo g c)^r) = pair (returnTo f c) (g^r) := by
  refine Fintype.expect_equiv (Equiv.subLeft c) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply,returnTo,sub_sub_cancel,Pi.pow_apply]

lemma return_both [NeZero X] (f g : ZMod X → ℝ) (c : ZMod X) (r : ℕ) :
    pair (returnTo f c) ((returnTo g c)^r) = pair f (g^r) := by
  rw [return_symm,show returnTo (returnTo f c) c = f by
    funext x
    simp only [returnTo,sub_sub_cancel] ]

lemma aligned_reflect [NeZero X] (hm : m ≤ p) (hq : q ≤ p) (hr : r ≤ p)
    (hp : wheel p.factorial ∣ X) (c : ZMod X) (d h t j : ℕ) :
    AlignedAt p (returnTo (wheelRaw m X) c)
      (returnTo (terrain q X t j) c) (terrain r X d h) := by
  have hu := aligned_wheels hm hq hr hp d h t j
  exact ⟨return_inv hu.anchor c,return_inv hu.first c,hu.comp⟩


end
end Linnik2.Pier

end

/- TideRated -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

open Linnik2.Sail
variable {t : ℕ}

theorem rated_reflect (hd : 0 < d) (hh : 0 < h) (ht : 0 < t) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m q r : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel n.factorial ∣ X → wheel m.factorial ∣ X →
    wheel q.factorial ∣ X → wheel r.factorial ∣ X → ∀ c : ZMod X,
    Rated (ray X d h) (wheelRaw n X) (returnTo (wheelRaw m X) c)
      (returnTo (terrain q X t j) c) (terrain r X d h) C := by
  obtain ⟨A,hA,h₁⟩ := moved_moment hd hh 5
  obtain ⟨B,hB,h₂⟩ := moved_moment hd hh 6
  obtain ⟨D,hD,h₃⟩ := anchored_moment ht hj (by decide : 5 ≤ 8)
  refine ⟨A+B+D,by positivity,fun n m q r => ?_⟩
  filter_upwards [h₁ n m,h₂ n m,h₁ m n,h₃ q,h₁ m r] with X hm' hm'' hn' hq' hr'
  intro _ hn hm hq hr c
  refine ⟨raw_nn _ _,fun _ => raw_nn _ _ _,fun _ => terrain_nn _ _ _ _ _,
    terrain_nn _ _ _ _,?_,?_,?_,?_,?_⟩
  · rw [return_shift,return_symm]
    exact (hm' hn hm c).trans (by linarith)
  · rw [return_shift,return_symm]
    exact (hm'' hn hm c).trans (by linarith)
  · exact (hn' hm hn c).trans (by linarith)
  · rw [return_both]
    exact (hq' hq m hm).trans (by linarith)
  · exact (hr' hm hr c).trans (by linarith)


end
end Linnik2.Pier

end

/- SurfUniform -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def RefRates (o : Run s (k+1) neutral η) (d h t j : ℕ) (C : ℝ) :=
  ∀ m q r : ℕ, ∀ᶠ x in o.models,
    ∀ c : x.Space, Rated (ray x.modulus d h) (primeBase x) (returnTo (wheelRaw m x.modulus) c)
      (returnTo (terrain q x.modulus t j) c) (terrain r x.modulus d h) C

lemma Run.find_refRates (o : Run s (k+1) neutral η)
    (hd : 0 < d) (hh : 0 < H) (ht : 0 < t) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ RefRates o d H t j C := by
  obtain ⟨C,hC,hb⟩ := rated_reflect hd hh ht hj
  refine ⟨C,hC,fun m q r => o.on_ring (P₀:=fun n X [_] =>
    ∀ c : ZMod X, Rated (ray X d H) (wheelRaw n X) (returnTo (wheelRaw m X) c)
      (returnTo (terrain q X t j) c) (terrain r X d H) C) ?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop q,eventually_ge_atTop r]
    with n hm hq hr
  filter_upwards [hb n m q r] with X hX
  intro _ hn
  exact hX hn ((wheel_chain hm).trans hn) ((wheel_chain hq).trans hn)
    ((wheel_chain hr).trans hn)

variable {σ : ℝ}

lemma ShadeFit.ref_preserve (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hV : ShadeFit 𝒱 U V i D δ σ) (hD : 0 < D) (hc : RefRates o d H t j C)
    (hp : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ Terms C ε M δ D (D+6) R σ B K)
    (m q : ℕ) :
    ∀ᶠ x in 𝒱, ∀ c : x.Space,
      wsize (returnTo (wPair m q t j x) c) (leveled d H Y x - traceAt d H V x) ≤ ε := by
  have hb := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨K,hK,hp'⟩ := hp _ hb
  obtain ⟨r,hr⟩ := (o.ground_approx hd hh hK).exists
  let p := m+q+r
  filter_upwards [hV.fit,hV.fee p,(o.base_budget p).filter_mono hv,hr.filter_mono hv,
    (hY.level_mass hd hh V hK).filter_mono hv,(hc m q r).filter_mono hv,
    (o.tends.eventually_ge_atTop p).filter_mono hv] with x hfit ha hz hground hm hx hn
  intro c
  have hw := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have h₀ := aligned_reflect (m:=m) (q:=q) (r:=r) (by unfold p;omega)
    (by unfold p;omega) (by unfold p;omega) hw c d H t j
  exact (hx c).preserve h₀ hp' (by positivity) hb
    (fun z => (le_abs_self _).trans (cube.mp (raw_cap m _) (c-z))) hz ha hfit.2.1 hfit.2.2
    (hY.level_bound _ hfit.2.1) hm hground


theorem Profile.ref_uniform (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < t) (hj : 0 < j) (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < ε) :
    ∃ V : FieldAt, FromTrain 𝒱 s (k+1) V ∧
      ∀ m q : ℕ, ∀ᶠ x in 𝒱,
        ∀ c : x.Space, wsize (returnTo (wPair m q t j x) c) (leveled d H Y x - traceAt d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.find_refRates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  obtain ⟨Q,U,D,hD,hu,hU⟩ := o.settle hv hδ
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  obtain ⟨i,V,hV⟩ := hU σ hσ
  refine ⟨V,⟨Q,i,D,hD,?_⟩,hV.ref_preserve hY hd hh hv hD hc hp'⟩
  filter_upwards [hu,hV.fit] with x hx hx'
  obtain ⟨z,hz,hz'⟩ := hx'.1
  exact ⟨U x,z,hx.1,hx.2,hz,hz'⟩


end
end Linnik2.Cubes.Full.Half

end

/- TideDrift -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma Thin.move {a : I → ℤ} (ha : Thin S k ε a) (κ : ℤ) :
    Thin S k ε (fun i => a i - κ) := by
  intro w
  simp only [show ∀ i, w - (a i - κ) = w + κ - a i by intro i;ring]
  exact ha _

def drift (d h b j X : ℕ) (κ : ℤ) (F : (Node → ℤ) → ℝ) :=
  𝔼 u, 𝔼 v, F (points (rays d h X) (fun i => rays b j X i - κ) u v)

lemma drift_mono (d h b j X : ℕ) (κ : ℤ) {F G : (Node → ℤ) → ℝ} (hfg : ∀ s, F s ≤ G s) :
    drift d h b j X κ F ≤ drift d h b j X κ G :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ => hfg _

theorem drift_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ κ : ℤ,
      drift d h b j X κ (fun s => energy k (hits (Ram.extra (wheel n.factorial) N) s)) ≤ ε := by
  have hP : 0 < pairs := Fintype.card_pos
  let δ := ε/(pairs:ℝ)
  have hδ : 0 < δ := div_pos he (Nat.cast_pos.mpr hP)
  filter_upwards [spoke_small hh hd (Nat.mul_pos hk hP) hδ,
    spoke_small hj hb (Nat.mul_pos hk hP) hδ] with n hn hn'
  intro N
  let S := Ram.extra (wheel n.factorial) N
  have hc (M : ℕ) (hm : S.card + 1 ≤ M) : S.card ≤ M^3 :=
    le_trans (by omega : S.card ≤ M) (Nat.le_self_pow (by decide) _)
  filter_upwards [(span_grows hd).eventually hn,(span_grows hb).eventually hn',
    (span_grows hd).eventually_ge_atTop (S.card+1),
    (span_grows hb).eventually_ge_atTop (S.card+1)] with X hX ht hx hy
  let : NeZero (span d X) := ⟨by omega⟩
  let : NeZero (span b X) := ⟨by omega⟩
  intro κ
  exact (energy_mean hδ.le (hX _ (outer_outside n N) (hc _ hx))
    ((ht _ (outer_outside n N) (hc _ hy)).move κ)).trans_eq (mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr hP.ne'))



end
end Linnik2.Pier

end

/- TideEnds -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {Y Z : (Node → ℤ) → ℝ}

lemma drift_affine [NeZero (span d X)] [NeZero (span b X)] (h j : ℕ) (κ : ℤ)
    (hY : ∀ s, Y s ≤ A + B*Z s) :
    drift d h b j X κ Y ≤ A + B*drift d h b j X κ Z := by
  refine (drift_mono _ _ _ _ _ κ hY).trans ?_
  simp only [drift,expect_add_distrib,expect_const univ_nonempty,←mul_expect,le_refl]

theorem drift_head (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ κ : ℤ,
      drift d h b j X κ (fun s => (gain N.primeFactors s+1)^2) ≤ C := by
  let k := 2*(2*Fintype.card Node)
  have hk : 0 < k := by unfold k;positivity
  obtain ⟨n,hn⟩ := (drift_small hd hh hb hj hk zero_lt_one).exists
  let W := wheel n.factorial
  let A := exp ((k:ℝ)*tolls W.primeFactors)
  have ha : 0 < A := exp_pos _
  refine ⟨A+A,by positivity,fun N => ?_⟩
  filter_upwards [hn N,(span_grows hd).eventually_ge_atTop 1,
    (span_grows hb).eventually_ge_atTop 1] with X hx hm hm'
  let : NeZero (span d X) := ⟨by omega⟩
  let : NeZero (span b X) := ⟨by omega⟩
  have he (s : Node → ℤ) : (gain N.primeFactors s+1)^2 ≤
      A + A * energy k (hits (Ram.extra W N) s) := by
    rw [add_comm A,←mul_add_one]
    exact head_point N (wheel_pos (Nat.factorial_pos n)) s
  intro κ
  exact (drift_affine h j κ he).trans (add_le_add_right (mul_le_of_le_one_right ha.le (hx κ)) A)



theorem drift_tail (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ κ : ℤ,
      drift d h b j X κ (fun s => recoil (Ram.extra (wheel n.factorial) N) s ^ 2) ≤ ε := by
  let k := Fintype.card Node
  have ht : Tendsto (fun n : ℕ => 2*((k:ℝ)^2 * (n:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((k:ℝ)^2)).pow 2).const_mul 2
  filter_upwards [drift_small hd hh hb hj (by positivity : 0 < 2*(2*Fintype.card Node))
    (by positivity : 0 < ε/4),ht.eventually (ge_mem_nhds (half_pos he)),
    eventually_ge_atTop 1] with n hn hl hn'
  intro N
  filter_upwards [hn N,(span_grows hd).eventually_ge_atTop 1,
    (span_grows hb).eventually_ge_atTop 1] with X hx hm hm'
  let : NeZero (span d X) := ⟨by omega⟩
  let : NeZero (span b X) := ⟨by omega⟩
  intro κ
  have h₀ := drift_affine (X:=X) (d:=d) (b:=b) h j κ (tail_point hn' N)
  change 2*((Fintype.card Node:ℝ)^2 * (n:ℝ)⁻¹)^2 ≤ ε/2 at hl
  linarith only [h₀,hx κ,hl]



end
end Linnik2.Pier

end

/- TideFee -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma drift_tangent (d h b j X : ℕ) (κ : ℤ) (Y Z : (Node → ℤ) → ℝ) (A : ℝ) :
    2*A*drift d h b j X κ (fun s => Y s*Z s) ≤ A^2 * drift d h b j X κ (fun s => Y s^2)
      + drift d h b j X κ (fun s => Z s^2) := by
  simp only [drift,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun u _ => expect_le_expect fun v _ => ?_
  let s := points (rays d h X) (fun i => rays b j X i - κ) u v
  linarith only [sq_nonneg (A*Y s - Z s)]

theorem drift_fee (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ κ : ℤ,
      drift d h b j X κ (fee (wheel n.factorial) N) ≤ ε := by
  obtain ⟨C,hC,ho⟩ := drift_head hd hh hb hj
  let A := ε/C
  have ha : 0 < A := by unfold A;positivity
  filter_upwards [drift_tail hd hh hb hj (by positivity : 0 < A*ε)] with n hn
  intro N
  let W := wheel n.factorial
  filter_upwards [hn N,ho W] with X hx hx'
  intro κ
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  refine (drift_tangent _ _ _ _ _ κ (fun s => gain W.primeFactors s + 1)
    (recoil (Ram.extra W N)) A).trans ?_
  have e : A^2*C = A*ε := by rw [sq,mul_assoc,show A*C = ε from div_mul_cancel₀ _ hC.ne']
  linarith only [hx κ,mul_le_mul_of_nonneg_left (hx' κ) (sq_nonneg A),e]


theorem drift_window (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ κ : ℤ, ∀ g : ZMod X → ℝ,
        Invariant (wheel q.factorial) g → (∀ x, |g x| ≤ 1) →
        drift d h b j X κ (fun s =>
          𝔼 x, window (wheelRaw m X) (g*(wheelRaw n X-wheelRaw q X)) s x) ≤ ε := by
  have hD : 0 < (Fintype.card Form:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [drift_fee hd hh hb hj (div_pos he hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq (wheel n.factorial)] with X hx
  intro _ hn κ g hg hg'
  refine (drift_mono _ _ _ _ _ κ (window_le h₀ h₁ hn hg hg')).trans ?_
  simp only [drift,←mul_expect]
  exact (le_div_iff₀' hD).mp (hx κ)



end
end Linnik2.Pier

end

/- TideFour -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

lemma planks_drift (d h b j X : ℕ) (κ : ℤ) (g z : ZMod X → ℝ)
    (r : Bool → Fin (span d X)) (t : Bool → Fin (span b X)) (x : ZMod X) :
    planks (ray X d h) (fun i => ray X b j i - (κ:ZMod X)) g z r t x =
      window z g (points (rays d h X) (fun i => rays b j X i - κ) r t) x := by
  simp only [planks,column,window,points,branch,sub_zero,Int.cast_neg,Int.cast_sub,
    rays,beam,Int.cast_natCast,ray,prod_mul_distrib,Fintype.prod_prod_type]
  simp only [sub_eq_add_neg,add_assoc]

lemma return_move [NeZero X] (hw : wheel m.factorial ∣ X)
    (g : ZMod X → ℝ) (a : I → ZMod X) (κ : ℤ) :
    shift a (returnTo (wheelRaw m X) (κ:ZMod X)*g) =
      shift (fun i => a i - (κ:ZMod X)) (wheelRaw m X * fun x => g (x+κ)) := by
  funext x
  rw [shift_at,shift_at]
  refine expect_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply,returnTo]
  rw [←raw_neg hw (κ-(x+a i)),neg_sub,add_sub_assoc,add_assoc x (a i-κ),
    sub_add_cancel]

lemma return_four [NeZero X] (hw : wheel m.factorial ∣ X)
    (hu : ∀ x, |f x| ≤ 1) (hv : ∀ x, |g x| ≤ 1) (d h b j : ℕ) (κ : ℤ) (T₀ : ZMod X → ℝ) :
    Model.pair T₀ (shift (ray X d h) f * shift (ray X b j) (returnTo (wheelRaw m X) κ*g)) ^ 4 ≤
      drift d h b j X κ (fun s => 𝔼 x, window (wheelRaw m X) T₀ s x) := by
  rw [return_move hw]
  simpa only [drift,planks_drift] using
    wrap_four (raw_nn m X) (raw_mean hw) hu (v:=fun x => g (x+κ)) (fun x => hv _) (ray X d h)
      (fun i => ray X b j i - (κ:ZMod X)) T₀


end
end Linnik2.Pier

end

/- TideMass -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

theorem return_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ χ : ZMod X → ℝ,
      Invariant (wheel q.factorial) χ → (∀ x, |χ x| ≤ 1) →
      ∀ f g : ZMod X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |Model.pair (χ*(wheelRaw n X-wheelRaw q X))
        (shift (ray X d h) f * shift (ray X b j) (returnTo (wheelRaw m X) c*g))| ≤ ε := by
  filter_upwards [drift_window hd hh hb hj (pow_pos he 4)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq m n h₀ h₁] with X hx
  intro _ hn c χ hi hχ f g hf hg
  have hw := (wheel_chain h₁).trans hn
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) he.le
  rw [Even.pow_abs (by decide : Even 4)]
  have he := (return_four hw hf hg d h b j (c.val:ℤ) _).trans (hx hn (c.val:ℤ) χ hi hχ)
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using he


theorem return_mass (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ χ : ZMod X → ℝ,
      Invariant (wheel q.factorial) χ → (∀ x, |χ x| ≤ 1) →
      ∀ f ∈ Cube (ZMod X) D,
      Model.mass (returnTo (wheelRaw m X) c * shift (-(ray X d h))
        (χ * (wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) ≤ ε := by
  filter_upwards [return_small hb hj hd hh (div_pos he hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq m n h₀ h₁] with X hx
  intro _ hn c χ hi hχ f hf
  rw [←one_mul (Model.mass _)]
  refine l1 zero_le_one fun g hg => ?_
  have hf' : ∀ x, |(D⁻¹ • f) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hf _)
  have he' := hx hn c χ hi hχ _ _ hf' (cube.mp hg)
  simp only [Model.pair,Pi.mul_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    mul_assoc,mul_left_comm _ D⁻¹,←mul_expect,abs_mul,abs_of_pos (inv_pos.mpr hD)] at he'
  have hd' := (inv_mul_le_iff₀ hD).mp he'
  rw [mul_div_cancel₀ _ hD.ne'] at hd'
  rw [show Model.pair g (returnTo (wheelRaw m X) c * shift (-(ray X d h))
      (χ * (wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) =
      Model.pair (returnTo (wheelRaw m X) c*g) (shift (-(ray X d h))
        (χ * (wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) from
        expect_congr rfl fun x _ => by simp only [Pi.mul_apply];ring,
    pair_adj,neg_neg]
  simpa only [Model.pair,Pi.mul_apply,mul_assoc] using hd'



end
end Linnik2.Pier

end

/- TideSeries -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

theorem series_return (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    {α : J → ℕ} (hα : ∀ i, 0 < α i) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ χ y : J → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (χ i)) → (∀ i x, |χ i x| ≤ 1) →
      (∀ i, y i ∈ Cube (ZMod X) D) →
      Model.mass (returnTo (wheelRaw m X) c * shift (-(ray X d h))
        ((wheelRaw n X-wheelRaw q X) * series b α χ y)) ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)
  have hp : 0 < δ := by unfold δ;positivity
  filter_upwards [eventually_all.mpr (fun i => return_mass hd hh hb (hα i) hD hp)] with q hq
  intro m n h₀ h₁
  filter_upwards [eventually_all.mpr (fun i => hq i m n h₀ h₁)] with X hx
  intro _ hn c χ y hi hχ hy
  refine (mass_series _ _ _ _ _ _ _ _).trans ((sum_le_sum fun i _ =>
    hx i hn c _ (hi i) (hχ i) _ (hy i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))



end
end Linnik2.Pier

end

/- SurfReturn -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

theorem FromTrain.freeze_return (hV : FromTrain 𝒱 s (k+1) V) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ᶠ x in 𝒱,
    ∀ c : x.Space, Model.mass (returnTo (wheelRaw m x.modulus) c * (traceAt d H V x - fixedTrace q d H V x)) ≤ ε := by
  obtain ⟨Q,i,D,_,hf⟩ := hV
  have hb := Nat.factorial_pos Q.stage
  have hu : 0 < 1+Q.radius := add_pos zero_lt_one Q.pos
  have hl := series_return hd hh hb (fun j => (Q.direction_bounds k j).1) hu he
  filter_upwards [hl,eventually_ge_atTop i] with q hq hi
  intro m hm
  have h₀ := o.on_ring (P₀:=fun n X [_] => ∀ c : ZMod X, ∀ χ y :
      Option (Table (k+1) Q.count) → ZMod X → ℝ,
      (∀ j, Invariant (wheel q.factorial) (χ j)) → (∀ j z, |χ j z| ≤ 1) →
      (∀ j, y j ∈ Cube (ZMod X) (1+Q.radius)) →
      Model.mass (returnTo (wheelRaw m X) c * shift (-(ray X d H))
        ((wheelRaw n X-wheelRaw q X) * series Q.stage.factorial (Q.directions k) χ y)) ≤ ε)
      ((eventually_ge_atTop m).mono fun n hn => hq m n hm hn)
  filter_upwards [h₀.filter_mono hv,hf,(o.span hb).filter_mono hv] with x hx hy hs
  obtain ⟨u,z,hu,_,hz,heq⟩ := hy
  let : NeZero (span Q.stage.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,y,h₁,h₂,h₃,h₄⟩ := pack_shade hu hz hi
  intro c
  rw [trace_gap,heq,h₄]
  exact hx c f y h₁ h₂ h₃



theorem FromTrain.square_return (hV : FromTrain 𝒱 s (k+1) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (ht : 0 < t) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
      ∀ c : x.Space, wsize (returnTo (wPair m i t j x) c) (traceAt d H V x - fixedTrace q d H V x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.find_refRates hd hh ht hj
  obtain ⟨D,hD,hu⟩ := hV.cube
  let R := 2*(C+(2*(1+D))^5*(C+C))/ε
  have hr : 0 < R := by unfold R;positivity
  have hR : C+(2*(1+D))^5*(C+C) ≤ R*ε/2 := by
    unfold R
    rw [div_mul_cancel₀ _ he.ne',mul_div_cancel_left₀ _ (by norm_num)]
  filter_upwards [hV.freeze_return hv hd hh (show 0 < R*ε/(2*R^4) by positivity)] with q hq
  intro m hm i
  filter_upwards [hu,hq m hm,(hc m i q).filter_mono hv] with x hx hy hz
  intro c
  exact dock_average (hz c) (by positivity) hr hR (trace_compare q d H x hx) (hy c)

theorem Profile.fixed_return (hY : Profile o d H Y) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < t) (hj : 0 < j) (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < ε) :
    ∃ V : FieldAt, FromTrain 𝒱 s (k+1) V ∧
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
        ∀ c : x.Space, wsize (returnTo (wPair m i t j x) c) (leveled d H Y x - fixedTrace q d H V x) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  obtain ⟨V,hV,h⟩ := hY.ref_uniform hd hh ht hj hv hd'
  refine ⟨V,hV,?_⟩
  filter_upwards [hV.square_return hv hd hh ht hj hd'] with q hq
  intro m hm i
  filter_upwards [h m i,hq m hm i] with x hx hx'
  intro c
  have hz : ∀ z, 0 ≤ returnTo (wPair m i t j x) c z := fun z =>
    mul_nonneg (raw_nn m x.modulus (c-z)) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left (hx c) zero_le_two)
    (mul_le_mul_of_nonneg_left (hx' c) zero_le_two)).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- FlipAxis -/
section
namespace Linnik2.GridCS
open Finset Function Model
open scoped BigOperators Classical
noncomputable section

variable {I J G : Type*} [DecidableEq I] [AddCommGroup G]

def mirror (b : Bool) (x : G) := if b then -x else x

lemma mirror_add (b : Bool) (x y : G) : mirror b (x+y) = mirror b x + mirror b y := by
  cases b <;> simp [mirror,add_comm]

lemma mirror_mirror (b : Bool) (x : G) : mirror b (mirror b x) = x := by
  cases b <;> simp [mirror]

def cycleFaces (c : I → Bool) (S : Finset I) [Fintype I] :=
  univ.filter (fun i => if c i then i ∉ S else i ∈ S)

variable [Fintype I]

lemma cycleFaces_self (c : I → Bool) (S : Finset I) : cycleFaces c (cycleFaces c S) = S := by
  ext i
  cases he : c i <;> simp [cycleFaces,he]

lemma mixed_sign (c : I → Bool) (a : I → J → G) (z v : I → J) (S : Finset I) (i : I) :
    mirror (c i) (a i (mix S z v i)) =
    a i (mix (cycleFaces c S) z v i) - (if c i then a i (z i) + a i (v i) else 0) := by
  cases he : c i <;> by_cases h : i ∈ S <;> simp [mirror,mix,cycleFaces,h,he]

def pathFee (c : I → Bool) (a : I → J → G) (z v : I → J) :=
  ∑ i, if c i then a i (z i) + a i (v i) else 0

lemma offset_sign (c : I → Bool) (a : I → J → G) (z v : I → J) (S : Finset I) :
    offset (fun i j => mirror (c i) (a i j)) (mix S z v) =
      offset a (mix (cycleFaces c S) z v) - pathFee c a z v := by
  simp only [offset,pathFee,←sum_sub_distrib,mixed_sign]

lemma corners_mirror (c : I → Bool) (a : I → J → G) (w : G → ℝ) (z v : I → J) (x : G) :
    corners univ (fun t => w (x - offset (fun i j => mirror (c i) (a i j)) t)) z v =
      corners univ (fun t => w (x + pathFee c a z v - offset a t)) z v := by
  refine prod_bij' (fun S _ => cycleFaces c S) (fun S _ => cycleFaces c S)
    (fun _ _ => mem_powerset.mpr (subset_univ _))
    (fun _ _ => mem_powerset.mpr (subset_univ _))
    (fun S _ => cycleFaces_self c S) (fun S _ => cycleFaces_self c S) ?_
  intro S _
  simp only [offset_sign]
  congr 1
  abel

variable [Fintype G] [Fintype J]

lemma volume_reorder (a : I → J → G) (w : G → ℝ) :
    volume a w = 𝔼 v, 𝔼 z, 𝔼 x, corners univ (fun t => w (x-offset a t)) z v := by
  rw [volume,expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm ..

theorem volume_mirror (c : I → Bool) (a : I → J → G) (w : G → ℝ) :
    volume (fun i j => mirror (c i) (a i j)) w = volume a w := by
  rw [volume_reorder,volume_reorder]
  refine expect_congr rfl fun v _ => expect_congr rfl fun z _ => ?_
  simp only [corners_mirror]
  exact mean_shift (pathFee c a z v) (fun x => corners univ (fun t => w (x-offset a t)) z v)


end
end Linnik2.GridCS

end

/- FlipEmbed -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

lemma embed_mirror (e : Bool) (W r : ℕ) (x : ZMod N) (a : ℕ) :
    mirror e (embed W r (x+mirror e (a:ZMod N))) =
      mirror e (embed W r x) + (↑(W*a):ZMod (W*N)) := by
  cases e with
  | false => exact embed_add W r x a
  | true =>
    simp only [mirror,ite_true]
    have h := embed_add W r (x + -(a:ZMod N)) a
    rw [neg_add_cancel_right] at h
    rw [h]
    abel

def mirPull (e : Bool) (r : ℕ) (d : Fin m → ℕ) (u : ZMod (W*N) → ℝ) (x : ZMod N) :=
  u (mirror e (embed W r x) + ↑(∑ i, d i))

lemma batch_mirror (M : ℕ) (d : J → Fin m → ℕ) (hd : ∀ j i, 2 ∣ d j i)
    (e : Bool) (u : ZMod (wheel B*N) → ℝ) (x : ZMod N) :
    batch M B d u (mirror e (embed (wheel B) r x)) =
      𝔼 j, shift (fun l : WordSpace M m => mirror e (leaps B N (d j) l))
        (mirPull e r (d j) u) x := by
  unfold batch
  refine expect_congr rfl fun j _ => ?_
  rw [shift_at]
  refine expect_congr rfl fun l _ => ?_
  rw [mirPull,leaps,embed_mirror,add_assoc,←Nat.cast_add,step_eq B (hd j)]


end
end Linnik2.Cubes.Full.Half

end

/- FlipFrame -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

structure Oriented (I : Type*) [Fintype I] [DecidableEq I] (B M k N C : ℕ) [NeZero N] [NeZero (wheel B)]
    (Z : ZMod (wheel B*N) → ℝ) (ε : ℝ) (V : ℕ → ZMod N → ℝ) : Prop where
  control : ∀ a : I → Fin k → ℕ, Forms B C a → ∀ r : ℕ,
    volume (fun i => Words.leaps B N (a i) : I → WordSpace M k → ZMod N) (V r-1) ≤ ε
  glob : ∀ f : ZMod (wheel B*N) → ℝ, ∀ D,
    (∀ r : Fin (wheel B), |𝔼 x : ZMod N, (V r.val x-1) * f (embed (wheel B) r.val x)| ≤ D) →
    |𝔼 x, Z x * f x| ≤ D

variable [NeZero (wheel B)] [NeZero M] [Nonempty I] [Nonempty J] {Z : ZMod (wheel B*N) → ℝ}

theorem Oriented.many (h : Oriented I B M m N C Z (σ^(2^Fintype.card I)) V)
    (hs : 0 ≤ σ) (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (e : I → Bool) (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ 1) (r : ℕ) :
    |𝔼 x : ZMod N, (V r x-1) *
      ∏ i, batch M B (d i) (u i) (mirror (e i) (embed (wheel B) r x))| ≤ σ := by
  have ev (i : I) (j : J) (k : Fin m) : 2 ∣ d i j k := (hd (fun _ => j)).even i k
  simp only [batch_mirror _ _ (ev _),prod_average,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro a _
  have hv := h.control _ (hd a) r
  rw [←volume_mirror e] at hv
  exact GridCS.root hs hv (fun i => mirPull (e i) r (d i (a i)) (u i))
    (fun i _ => hu i _)

theorem Oriented.test (h : Oriented I B M m N C Z (σ^(2^Fintype.card I)) V)
    (hs : 0 ≤ σ) (d : I → J → Fin m → ℕ) (hd : Valid B C d)
    (e : I → Bool) (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ 1)
    (v : ℕ → ℝ) (hv : ∀ r < wheel B, |v r| ≤ 1) :
    |𝔼 x, Z x * (v (x.val % wheel B) *
      ∏ i, batch M B (d i) (u i) (mirror (e i) x))| ≤ σ := by
  apply h.glob
  intro r
  simp only [embed_id r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv _ r.isLt)).trans
    (h.many hs d hd e u hu r.val)


end
end Linnik2.Cubes.Full.Half

end

/- FlipRange -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

def Mirrored (I : Type*) [Fintype I] (d k n : ℕ) [NeZero X] (Z : ZMod X → ℝ) (ε : ℝ) :=
  ∀ e : I → Bool, ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
  ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
  ∀ v ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) v →
  |𝔼 x, Z x * (v x * ∏ i, fullTest X d (a i) (u i) (mirror (e i) x))| ≤ ε

abbrev AlignedVolume (I : Type*) [Fintype I] [DecidableEq I] (k n N : ℕ)
    [NeZero N] (Z : Dom n N → ℝ) (ε : ℝ) :=
  ∃ V, Oriented I n.factorial (span n.factorial (wheel n.factorial*N)) k N
    (n*2^n.factorial) Z (ε^(2^Fintype.card I)) V

theorem period_mirror [Nonempty I] {Z : Dom n N → ℝ} (hd : 0 < d) (he : 0 ≤ ε)
    (hb : d*b = n.factorial) (hpos : 0 < span n.factorial (wheel n.factorial*N))
    (h : AlignedVolume I k n N Z ε)
    (e : I → Bool) (a : I → Fin k → ℕ) (ha : ∀ i j, 0 < a i j) (hc : ∀ i j, a i j ≤ n)
    (u : I → Dom n N → ℝ) (hu : ∀ i x, |u i x| ≤ 1)
    (v : Dom n N → ℝ) (hv : v ∈ Cube (Dom n N) 1) (hv' : Invariant (wheel n.factorial) v) :
    |𝔼 x, Z x * (v x *
      ∏ i, probeList (strideDepth b n N) d (a i) (u i) (mirror (e i) x))| ≤ ε := by
  have hp : 0 < d*b := hb.symm ▸ Nat.factorial_pos n
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  let : NeZero (span n.factorial (wheel n.factorial*N)) := ⟨hpos.ne'⟩
  obtain ⟨V,hV⟩ := h
  have hf := hV.test he _ (valid_multi hd hb a ha hc) e u hu (fun j => v ↑j)
    (fun j _ => cube.mp hv _)
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun x _ => ?_))) hf
  simp only [strideDepth,split_multi,hb,inv_at hv' x]


end
end Linnik2.Cubes.Full.Half

end

/- FlipAdjusted -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

theorem adjusted_mirror [Nonempty I] {Z : ∀ N, Dom n N → ℝ}
    (hd : 0 < d) (h₀ : d ≤ n) (he : 0 < ε) (hD : 0 < D)
    (hz : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], AlignedVolume I k n N (Z N) (ε/2))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Model.mass (Z N) ≤ D) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Mirrored I d k n (Z N) ε := by
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  let δ := ε/2/(D*Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_probe k hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hz,hm,(dilation (wheel_pos hb)).eventually hx] with N hN hw hX
  intro _ e a ha hc u hu v hv hv'
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  refine (price_sup (ε:=(Fintype.card I:ℝ)*δ) hw ?_).trans
    ((add_le_add (period_mirror hd (half_pos he).le hb'.symm hX.1 hN e a ha hc u hu v hv hv') le_rfl).trans_eq ?_)
  · intro x
    rw [←mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv x)).trans
    have hq := short_gap univ _ _ (fun i => fullTest_bound (d:=d) (a i) (hu i) (mirror (e i) x))
      (fun i => list_cap (M:=strideDepth b n N) d (a i) (hu i) (mirror (e i) x))
      (fun i => hX.2.2 (a i) (u i) (hu i) (mirror (e i) x))
    rwa [card_univ] at hq
  unfold δ
  rw [←mul_assoc,mul_div_cancel₀ _ (by positivity),add_halves]


end
end Linnik2.Cubes.Full.Half

end

/- FlipBoth -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

variable [Nonempty I]

theorem Serves.oriented (hY : Serves I Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex I) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Mirrored I d k n (Y n N-omegaW n.factorial) ε := by
  filter_upwards [hY.volume k hk _ (pow_pos (half_pos he) (2^Fintype.card I)),hY.mass_bound,
    eventually_ge_atTop d] with n hn hm hn'
  have hb := Nat.factorial_pos n
  refine adjusted_mirror (Z:=fun N => Y n N-omegaW n.factorial) hd hn' he (by norm_num : (0:ℝ)<3)
    ?_ hm
  filter_upwards [hn,span_fit I (wheel_pos hb) hb (n*2^n.factorial) k] with N hN hs
  intro _
  obtain ⟨V,heq,hV⟩ := hN
  rw [heq]
  exact ⟨V,fun a ha => hV.2 _ a ha hs.2,wide_global hb⟩

theorem wheel_oriented (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Mirrored I d k n (smallWheel y (wheel n.factorial*N)-omegaW n.factorial) ε := by
  filter_upwards [fixed_available I hk (pow_pos (half_pos he) (2^Fintype.card I)),
    eventually_ge_atTop d] with n hn hn'
  intro y hy
  obtain ⟨z,hz,h⟩ := hn y
  have hb := Nat.factorial_pos n
  let C := |Shell.euler (primes y)| + residueMass n.factorial
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) (zero_lt_one.trans_le (residue_ge _))
  refine adjusted_mirror (Z:=fun N => smallWheel y (wheel n.factorial*N)-omegaW n.factorial)
    hd hn' he hC ?_ (Eventually.of_forall fun N _ =>
      expect_le univ_nonempty fun x _ => short_cap _ _ _ x)
  filter_upwards [h (n*2^n.factorial)] with N hN
  intro _
  exact ⟨fun r => (band n.factorial y).tilt (target n.factorial y r) z,hN,
    short_global hb hy hz⟩


end
end Linnik2.Cubes.Full.Half

end

/- FlipChange -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

omit [DecidableEq I] in
lemma Mirrored.limit [NeZero X] (hf : Mirrored I d k n f ε) (hm : m ≤ n) :
    Mirrored I d k m f ε := by
  intro e a ha hc u hu v hv hi
  exact hf e a ha (fun i j => (hc i j).trans hm) u hu v hv (inv_widen (wheel_chain hm) hi)

omit [DecidableEq I] in
lemma Mirrored.chain [NeZero X] {z : ZMod X → ℝ} (hf : Mirrored I d k n (f-z) (ε/2))
    (hg : Mirrored I d k n (z-g) (ε/2)) : Mirrored I d k n (f-g) ε := by
  intro e a ha hc u hu v hv hi
  specialize hf e a ha hc u hu v hv hi
  specialize hg e a ha hc u hu v hv hi
  simp only [Pi.sub_apply,sub_mul,expect_sub_distrib] at hf hg ⊢
  exact (abs_sub_le _ _ _).trans ((add_le_add hf hg).trans_eq (add_halves _))

variable [Nonempty I]

theorem wheel_oriented_raw (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      Mirrored I d k n (smallWheel y X-wheelRaw n X) ε := by
  filter_upwards [wheel_oriented (I:=I) hd hk he] with n hn
  intro y hy
  suffices h : ∀ᶠ X : ℕ in atTop, wheel n.factorial ∣ X →
      ∀ [NeZero X], Mirrored I d k n (smallWheel y X-wheelRaw n X) ε from
    h.mono fun _ hh _ hX => hh hX
  apply eventually_quotient
  filter_upwards [hn y hy,eventually_ge_atTop 1] with N hN hp
  let : NeZero N := ⟨by omega⟩
  intro _
  rw [show wheelRaw n (wheel n.factorial*N) = omegaW n.factorial from funext wheelRaw_eq]
  exact hN

theorem change_mirror (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → Mirrored I d k m (wheelRaw n X-wheelRaw m X) ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (wheel_oriented_raw (I:=I) hd hk (half_pos he))
  filter_upwards [eventually_ge_atTop K] with m hm
  intro n hn
  have hy := Nat.le_of_dvd (wheel_pos (Nat.factorial_pos n)) (wheel_chain hn)
  filter_upwards [hK m hm _ hy,hK n (hm.trans hn) _ le_rfl] with X h₁ h₂
  intro _ hx e a ha hc u hu v hv hi
  have h₃ := h₁ ((wheel_chain hn).trans hx) e a ha hc u hu v hv hi
  have h₄ := (h₂ hx).limit hn e a ha hc u hu v hv hi
  simp only [Pi.sub_apply,sub_mul,expect_sub_distrib] at h₃ h₄ ⊢
  rw [abs_sub_comm] at h₄
  exact (abs_sub_le _ _ _).trans ((add_le_add h₄ h₃).trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half

end

/- FlipSieve -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b q : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {V : ℕ → ZMod N → ℝ} {Y : Stream} {D : ℝ}
open Linnik2.Skew.Band.Mean

variable [Nonempty I]

theorem Serves.mirror_limit (hY : Serves I Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex I) < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n, m ≤ n → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Mirrored I d k m (Y n N-wheelRaw m (wheel n.factorial*N)) ε := by
  obtain ⟨q,hq⟩ := eventually_atTop.1 (hY.oriented hd hk (half_pos he))
  filter_upwards [change_mirror (I:=I) hd (by omega : 0 < k) (half_pos he),
    eventually_ge_atTop q] with m hm hm'
  intro n hn
  filter_upwards [hq n (hm'.trans hn),(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    (hm n hn)] with N hN hX
  intro _
  have ht := hX (dvd_mul_right ..)
  rw [show wheelRaw n (wheel n.factorial*N) = omegaW n.factorial from funext wheelRaw_eq] at ht
  exact (hN.limit hn).chain ht


end
end Linnik2.Cubes.Full.Half

end

/- SignedTerm -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

def signedWeave (d : ℕ) (e : I → Bool) (a : I → Fin k → ℕ)
    (u : I → ZMod X → ℝ) (x : ZMod X) :=
  ∏ i, fullTest X d (a i) (u i) (mirror (e i) x)

def SignedTerm (I : Type) [Fintype I] (d k n : ℕ) (D : ℝ) (v : ZMod X → ℝ) :=
  ∃ e : I → Bool, ∃ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) ∧ (∀ i j, a i j ≤ n) ∧
    ∃ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) ∧
    ∃ χ ∈ Cube (ZMod X) D, Invariant (wheel n.factorial) χ ∧ v = χ*signedWeave d e a u


/-- Finite sums of masked products. Each factor has its own displacement list. -/
inductive SignedSum (I : Type) [Fintype I] (d k n : ℕ) : (ZMod X → ℝ) → ℝ → Prop
  | mono {u : ZMod X → ℝ} (hu : SignedTerm I d k n 1 u) : SignedSum I d k n u 1
  | plus {u v : ZMod X → ℝ} {a b : ℝ}
    (hu : SignedSum I d k n u a) (hv : SignedSum I d k n v b) :
      SignedSum I d k n (u+v) (a+b)
  | scale {u : ZMod X → ℝ} {a : ℝ} (s : ℝ) (hu : SignedSum I d k n u a) :
      SignedSum I d k n (s • u) (|s| * a)

lemma SignedSum.nn (hf : SignedSum I d k n f A) : 0 ≤ A := by
  induction hf <;> positivity

lemma SignedTerm.double (hf : SignedTerm I d k n 1 f) (hg : SignedTerm I d k n 1 g) :
    SignedTerm (Bool × I) d k n 1 (f*g) := by
  obtain ⟨e,a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨r,b,hb,hb',v,hv,ψ,hψ,hψ',rfl⟩ := hg
  let w (p : Bool × I) := if p.1 then u p.2 else v p.2
  let c (p : Bool × I) := if p.1 then a p.2 else b p.2
  let l (p : Bool × I) := if p.1 then e p.2 else r p.2
  refine ⟨l,c, (fun p i => by unfold c;split;exact ha _ _;exact hb _ _),
    (fun p i => by unfold c;split;exact ha' _ _;exact hb' _ _),w,
    (fun p x => by unfold w;split;exact hu _ _;exact hv _ _),χ*ψ,
    (by simpa only [one_mul] using cube_mult hχ hψ),inv_times hχ' hψ',?_⟩
  rw [mul_mul_mul_comm]
  congr 1
  funext x
  simp only [Pi.mul_apply,signedWeave,Fintype.prod_prod_type,Fintype.prod_bool,w,c,l,
    Bool.false_eq_true,↓reduceIte]

lemma SignedSum.product (hf : SignedSum I d k n f A) (hg : SignedSum I d k n g B) :
    SignedSum (Bool × I) d k n (f*g) (A*B) := by
  induction hf with
  | plus _ _ a b => rw [add_mul,add_mul];exact a.plus b
  | scale s _ h => rw [smul_mul_assoc,mul_assoc (|s|)];exact h.scale _
  | mono hu =>
    rw [one_mul]
    induction hg with
    | mono hv => exact .mono (hu.double hv)
    | plus _ _ a b => rw [mul_add];exact a.plus b
    | scale s _ h => rw [mul_smul_comm];exact h.scale _



end
end Linnik2.Cubes.Full.Half

end

/- SignedDeck -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable [NeZero X]
def SignedDeck (I : Type) [Fintype I] (d k n : ℕ) (z : ZMod X → ℝ) (ε : ℝ) :=
  ∀ f g : ZMod X → ℝ, SignedTerm I d k n 1 f → SignedTerm I d k n 1 g →
    |pair z (f*g)| ≤ ε

lemma SignedDeck.product (hv : SignedDeck I d k n z ε)
    (hf : SignedSum I d k n f A) (hg : SignedSum I d k n g B) :
    |pair z (f*g)| ≤ A*B*ε := by
  have aux {a b c : ZMod X → ℝ} : pair z ((a+b)*c) = pair z (a*c) + pair z (b*c) := by
    simp only [Model.pair,add_mul,Pi.add_apply,mul_add,expect_add_distrib]
  induction hf with
  | plus _ _ h₁ h₂ =>
    rw [aux,add_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  | scale s _ ih =>
    rw [smul_mul_assoc,pair_right,abs_mul,mul_assoc (|s|),mul_assoc (|s|)]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono hu =>
    rw [one_mul]
    induction hg with
    | mono hv' => rw [one_mul];exact hv _ _ hu hv'
    | plus _ _ h₁ h₂ =>
      have hs {a b c : ZMod X → ℝ} : pair z (a*(b+c)) = pair z (a*b) + pair z (a*c) := by
        simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]
      rw [hs,add_mul]
      exact (abs_add_le ..).trans (add_le_add h₁ h₂)
    | scale s _ ih =>
      rw [mul_smul_comm,pair_right,abs_mul,mul_assoc (|s|)]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)


lemma Mirrored.deck {z : ZMod X → ℝ} (h : Mirrored (Bool × I) d k n z ε) :
    SignedDeck I d k n z ε := by
  intro f g hf hg
  obtain ⟨e,a,ha,hb,u,hu,v,hv,hi,hfg⟩ := hf.double hg
  rw [hfg]
  exact h e a ha hb u hu v hv hi


end
end Linnik2.Cubes.Full.Half

end

/- SignedPrice -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable [NeZero X]

def weighs_signed (d k n : ℕ) (I : Type) [Fintype I] (P ω : ZMod X → ℝ) (C ε : ℝ) :=
  ∀ f A, SignedSum I d k n f A →
    (𝔼 x, P x * f x ^ 2) ≤ C * ((𝔼 x, ω x * f x ^ 2) + A*A*ε)

lemma SignedDeck.weighs_signed {w : ZMod X → ℝ} (h : SignedDeck I d k n (z-w) ε)
    (hc : 0 ≤ C) (hP : ∀ x, P X x ≤ C * z x) : weighs_signed d k n I (P X) w C ε := by
  intro f A hf
  refine le_trans (b:= C * (𝔼 x, z x * f x ^ 2)) ?_ (mul_le_mul_of_nonneg_left ?_ hc)
  · exact (expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (hP x)
      (sq_nonneg (f x))).trans_eq (by simp only [mul_assoc,←mul_expect])
  have hi := (abs_le.mp (h.product hf hf)).2
  simp only [Model.pair,Pi.mul_apply,Pi.sub_apply,sub_mul,expect_sub_distrib,←sq] at hi
  rw [sq A] at hi
  exact (sub_le_iff_le_add'.mp hi)

section
variable [DecidableEq I] [Nonempty I]

theorem Setting.price_signed (p : Setting) (hj : p.first ≤ j)
    (hy : Serves (Bool × I) (p.narrow j)) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n, m ≤ n → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    weighs_signed d k m I (P (wheel n.factorial*N)) (wheelRaw m (wheel n.factorial*N))
      (4.001 * Setting.fee j) ε := by
  filter_upwards [hy.mirror_limit hd hk he] with m ht
  intro n hn
  filter_upwards [ht n hn,p.wide_le hj n,p.prime_dom n] with N hN hm hp
  intro _
  have h := Setting.fee_pos j
  refine hN.deck.weighs_signed (by positivity) fun x => (hp x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm x) (by norm_num)

end


def signedBound (I : Type) [Fintype I] (d k n : ℕ) (R : ℝ) (f : ZMod X → ℝ) :=
  ∃ A, SignedSum I d k n f A ∧ A ≤ R

lemma signedBound.fits {w : ZMod X → ℝ}
    (hw : weighs_signed d k n I (P X) w D η) (hf : signedBound I d k n R f)
    (h : (𝔼 x, w x * f x ^ 2) ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η) :
    (𝔼 x, P X x * f x ^ 2) ≤ D * (L+R*R*η) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine (hw f A hA).trans (mul_le_mul_of_nonneg_left (add_le_add h ?_) hD)
  exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self hA.nn ha) hη

omit [NeZero X] in
lemma signedBound.mix (hf : signedBound I d k n R f) (hg : signedBound I d k n R g) :
    signedBound (Bool × I) d k n (R*R) (f*g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,hA.product hB, mul_le_mul ha hb hB.nn (hA.nn.trans ha)⟩

end
end Linnik2.Cubes.Full.Half

end

/- SignedMotion -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

def relocate (e : Bool) (c : ZMod X) (f : ZMod X → ℝ) (x : ZMod X) :=
  f (mirror e x+c)

lemma mirror_comp (a b : Bool) (x : ZMod X) :
    mirror a (mirror b x) = mirror (a ^^ b) x := by
  cases a <;> cases b <;> simp [mirror]

lemma inv_relocate (hf : Invariant m f) (e : Bool) (c : ZMod X) :
    Invariant m (relocate e c f) := by
  intro x y
  have h : mirror e (↑m*y) = ↑m*mirror e y := by cases e <;> simp [mirror]
  rw [relocate,relocate,mirror_add,h,add_right_comm,hf]

lemma relocate_test (a : Fin k → ℕ) (e w : Bool) (u : ZMod X → ℝ) (c x : ZMod X) :
    fullTest X d a u (mirror e (mirror w x+c)) =
      fullTest X d a (fun z => u (z+mirror e c)) (mirror (e ^^ w) x) := by
  rw [mirror_add,mirror_comp]
  exact expect_congr rfl fun i _ => congrArg u (add_right_comm _ _ _)

lemma SignedTerm.move (hf : SignedTerm I d k n 1 f) (e : Bool) (c : ZMod X) :
    SignedTerm I d k n 1 (relocate e c f) := by
  obtain ⟨w,a,ha,hb,u,hu,v,hv,hi,rfl⟩ := hf
  refine ⟨fun i => w i ^^ e,a,ha,hb,fun i z => u i (z+mirror (w i) c),fun i z => hu i _,
    relocate e c v,cube.mpr (fun _ => cube.mp hv _),inv_relocate hi e c,?_⟩
  funext x
  simp only [relocate,Pi.mul_apply,signedWeave,relocate_test]

lemma SignedSum.move (hf : SignedSum I d k n f A) (e : Bool) (c : ZMod X) :
    SignedSum I d k n (relocate e c f) A := by
  induction hf with
  | mono h => exact .mono (h.move e c)
  | plus _ _ h g => exact h.plus g
  | scale r _ h => exact h.scale r

lemma signedBound.move (hf : signedBound I d k n R f) (e : Bool) (c : ZMod X) :
    signedBound I d k n R (relocate e c f) := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨A,hA.move e c,ha⟩


end
end Linnik2.Cubes.Full.Half

end

/- SignedAverage -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

lemma signedBound.weaken (hf : signedBound I d k m A f) (h : A ≤ B) :
    signedBound I d k m B f := by
  obtain ⟨r,hr,hc⟩ := hf
  exact ⟨r,hr,hc.trans h⟩

lemma signedBound.plus (hf : signedBound I d k m A f) (hg : signedBound I d k m B g) :
    signedBound I d k m (A+B) (f+g) := by
  obtain ⟨a,h,h₁⟩ := hf
  obtain ⟨b,p,h₂⟩ := hg
  exact ⟨_,h.plus p,add_le_add h₁ h₂⟩

lemma signedBound.scale (hf : signedBound I d k m A f) (c : ℝ) :
    signedBound I d k m (|c| * A) (c • f) := by
  obtain ⟨a,h,h₁⟩ := hf
  exact ⟨_,h.scale c,mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)⟩

lemma signed_zero (hm : 1 ≤ m) : signedBound I d k m 0 (0 : ZMod X → ℝ) := by
  have ht : SignedTerm I d k m 1 (0 : ZMod X → ℝ) :=
    ⟨fun _ => false,fun _ _ => 1,fun _ _ => zero_lt_one,fun _ _ => hm,fun _ _ => 0,
      fun _ _ => by simp,0,cube.mpr (fun _ => by simp),fun _ _ => rfl,(zero_mul _).symm⟩
  simpa using (show signedBound I d k m 1 (0 : ZMod X → ℝ) from ⟨1,.mono ht,le_rfl⟩).scale 0

omit [Fintype J] in
lemma signed_sum (hm : 1 ≤ m) (S : Finset J) {u : J → ZMod X → ℝ}
    (hu : ∀ i, signedBound I d k m D (u i)) :
    signedBound I d k m (S.card*D) (∑ i ∈ S, u i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (signed_zero (I:=I) (X:=X) (d:=d) (k:=k) hm)
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (hu i).plus ih

lemma signedBound.after (hf : signedBound I d k m D f) (hm : 1 ≤ m)
    [Nonempty J] (a : J → ZMod X) : signedBound I d k m D (shift a f) := by
  have ht := (signed_sum hm univ (fun i => hf.move false (a i))).scale (Fintype.card J:ℝ)⁻¹
  rw [abs_inv,Nat.abs_cast,card_univ,inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at ht
  convert ht using 1
  funext x
  simp only [shift_at,expect_eq_sum_div_card,card_univ,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    div_eq_inv_mul]
  rfl


end
end Linnik2.Cubes.Full.Half

end

/- SignedAtom -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

lemma SignedTerm.cover (hf : SignedTerm I d k m 1 f)
    (hg : g ∈ Cube (ZMod X) 1) (hi : Invariant (wheel m.factorial) g) :
    SignedTerm I d k m 1 (g*f) := by
  obtain ⟨e,a,ha,hb,u,hu,v,hv,hv',rfl⟩ := hf
  exact ⟨e,a,ha,hb,u,hu,g*v,by simpa only [one_mul] using cube_mult hg hv,inv_times hi hv',
    (mul_assoc ..).symm⟩

lemma SignedSum.cover (hf : SignedSum I d k m f A)
    (hg : g ∈ Cube (ZMod X) 1) (hi : Invariant (wheel m.factorial) g) :
    SignedSum I d k m (g*f) A := by
  induction hf with
  | mono h => exact .mono (h.cover hg hi)
  | plus _ _ h t => rw [mul_add];exact h.plus t
  | scale r _ h => rw [mul_smul_comm];exact h.scale _

lemma cube_recip (hB : 0 < B) (hg : g ∈ Cube (ZMod X) B) :
    B⁻¹ • g ∈ Cube (ZMod X) 1 := by
  refine cube.mpr fun x => ?_
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB,mul_one]
  exact cube.mp hg x

lemma signedBound.cover (hf : signedBound I d k m A f) (hB : 0 < B)
    (hg : g ∈ Cube (ZMod X) B) (hi : Invariant (wheel m.factorial) g) :
    signedBound I d k m (B*A) (g*f) := by
  obtain ⟨a,h,h₁⟩ := hf
  have hu : Invariant (wheel m.factorial) (B⁻¹ • g) := fun x y => congrArg (B⁻¹ * ·) (hi x y)
  have hh := (h.cover (cube_recip hB hg) hu).scale B
  rw [smul_mul_assoc,smul_inv_smul₀ hB.ne',abs_of_pos hB] at hh
  exact ⟨_,hh,mul_le_mul_of_nonneg_left h₁ hB.le⟩

lemma signed_probe {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (hm : ∀ i, a i ≤ m)
    (hD : 0 < D) (hf : f ∈ Cube (ZMod X) D) :
    signedBound Unit d k m D (fullTest X d a f) := by
  have ht : SignedTerm Unit d k m 1 (fullTest X d a (D⁻¹ • f)) := by
    refine ⟨fun _ => false,fun _ => a,fun _ => ha,fun _ => hm,fun _ => D⁻¹ • f,
      fun _ => cube.mp (cube_recip hD hf),1,cube.mpr (fun _ => abs_one.le),fun _ _ => rfl,?_⟩
    funext x
    simp [signedWeave,mirror]
  have he := (SignedSum.mono ht).scale D
  have eq : D • fullTest X d a (D⁻¹ • f) = fullTest X d a f := by
    funext x
    simp only [fullTest,probeList,Pi.smul_apply,smul_eq_mul,←mul_expect,mul_inv_cancel_left₀ hD.ne']
  rw [eq,abs_of_pos hD,mul_one] at he
  exact ⟨_,he,le_rfl⟩


end
end Linnik2.Cubes.Full.Half

end

/- SignedRows -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

lemma signed_one (hm : 1 ≤ m) [NeZero (span d X)] (k : ℕ) :
    signedBound Unit d k m 1 (1 : ZMod X → ℝ) := by
  convert
    (signed_probe (d:=d) (a:=fun _ : Fin k => 1) (f:=(1:ZMod X → ℝ))
      (fun _ => zero_lt_one) (fun _ => hm) zero_lt_one (cube.mpr fun _ => abs_one.le)) using 1
  funext x
  simp only [fullTest,probeList,Pi.one_apply,expect_const univ_nonempty]

lemma signed_row (hm : 1 ≤ m) {a : J → Fin k → ℕ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, a i j ≤ m)
    (hD : 0 < D) {u : J → ZMod X → ℝ} (hu : ∀ i x, |u i x| ≤ D) :
    signedBound Unit d k m (Fintype.card J*D) (rowSum d a u) := by
  have hh := signed_sum hm univ fun i =>
    signed_probe (d:=d) (ha i) (hb i) hD (cube.mpr (hu i))
  rw [card_univ] at hh
  convert hh using 1
  funext x
  rw [rowSum,Finset.sum_apply]

lemma signedBound.shade (hf : signedBound I d k m A f) (hz : Shade i z)
    (hi : i ≤ m) : signedBound I d k m A (shadeOff f z) := by
  have h : Invariant (wheel m.factorial) (1-z) := by
    intro x y
    simp only [Pi.sub_apply,Pi.one_apply,inv_widen (wheel_chain hi) hz.1 x y]
  have hg : 1-z ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    simp only [Pi.sub_apply,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr (hz.2 x).2)]
    exact sub_le_self _ (hz.2 x).1
  have he := hf.cover zero_lt_one hg h
  rw [one_mul,mul_comm] at he
  exact he


end
end Linnik2.Cubes.Full.Half

end

/- StrandStable -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s k neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

def StableBound (𝒱 : Ultrafilter Sample) (k : ℕ) (F : FieldAt) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝒱,
    ∃ f : x.Func, signedBound Unit r.factorial k m D f ∧ F x-f ∈ Cube x.Space ε

lemma StableBound.add (hf : StableBound 𝒱 k F) (hg : StableBound 𝒱 k G) :
    StableBound 𝒱 k (F+G) := by
  filter_upwards [hf,hg] with r h₁ h₂
  obtain ⟨B,hB,hb⟩ := h₁
  obtain ⟨C,hC,hc⟩ := h₂
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc] with m hm hm'
  intro ε he
  filter_upwards [hm _ (half_pos he),hm' _ (half_pos he)] with x hx hx'
  obtain ⟨f,hf',hu⟩ := hx
  obtain ⟨g,hg',hv⟩ := hx'
  refine ⟨f+g,hf'.plus hg',?_⟩
  have h := cube_add hu hv
  rw [add_halves] at h
  rw [Pi.add_apply,show F x+G x-(f+g) = (F x-f)+(G x-g) by abel]
  exact h

lemma StableBound.cover (hf : StableBound 𝒱 k F)
    (hD : 0 < D) (hq : ∀ᶠ x in 𝒱, G x ∈ Cube x.Space D ∧ Invariant (wheel q.factorial) (G x)) :
    StableBound 𝒱 k (G*F) := by
  filter_upwards [hf] with r h₁
  obtain ⟨B,hB,hb⟩ := h₁
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop q] with m hm hqm
  intro ε he
  filter_upwards [hm _ (div_pos he hD),hq] with x hx hg
  obtain ⟨f,hf',hu⟩ := hx
  refine ⟨G x*f,hf'.cover hD hg.1 (inv_widen (wheel_chain hqm) hg.2),?_⟩
  rw [Pi.mul_apply,←mul_sub]
  simpa only [mul_div_cancel₀ _ hD.ne'] using cube_mult hg.1 hu


end
end Linnik2.Cubes.Full.Half

end

/- StrandMove -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma stable_one (hv : (𝒱 : Filter Sample) ≤ o.models) :
    StableBound 𝒱 k (1 : FieldAt) := by
  refine Eventually.of_forall fun r => ⟨1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  intro ε he
  filter_upwards [(o.span (Nat.factorial_pos r)).filter_mono hv] with x hx
  let : NeZero (span r.factorial x.modulus) := ⟨hx.ne'⟩
  exact ⟨1,signed_one hm k,by simpa using (cube_zero (ι:=x.Space) he.le)⟩

lemma StableBound.reflect (hf : StableBound 𝒱 k F) (c : ∀ x : Sample, x.Space) :
    StableBound 𝒱 k (fun x => returnTo (F x) (c x)) := by
  filter_upwards [hf] with r h₁
  obtain ⟨B,hB,hb⟩ := h₁
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with m hm
  intro ε he
  filter_upwards [hm ε he] with x hx
  obtain ⟨f,hf',hu⟩ := hx
  refine ⟨_,hf'.move true (c x),cube.mpr fun z => ?_⟩
  simpa only [Pi.sub_apply,relocate,mirror,ite_true,returnTo,sub_eq_add_neg (c x) z, add_comm (c x)] using cube.mp hu (c x-z)

lemma StableBound.trace (hf : StableBound 𝒱 k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (h : ℕ) :
    StableBound 𝒱 k (fun x => shift (-(ray x.modulus d h)) (F x)) := by
  filter_upwards [hf] with r h₁
  obtain ⟨B,hB,hb⟩ := h₁
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with m hm hm'
  intro ε he
  filter_upwards [hm ε he,(o.span hd).filter_mono hv] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  exact ⟨_,hf'.after hm' (-(ray x.modulus d h)),by rw [←map_sub];exact cube_shift _ hu⟩


end
end Linnik2.Cubes.Full.Half

end
