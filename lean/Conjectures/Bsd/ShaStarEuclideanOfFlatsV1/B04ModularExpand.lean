import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1
import Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.B03ModularCore

noncomputable section

namespace Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Mod

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Filter

-- === RankCircuits/Modular/Digits.lean ===




variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}

namespace Digits

abbrev Index (k : ℕ) := Fin (2*k+1)

lemma signed {n : ℕ} {a : ℤ} (h : |a| ≤ 2^n) :
    ∃ z : Fin (n+1) → ℤ, (∀ i, |z i| ≤ 1) ∧ a = ∑ i, (2^i.val : ℤ) * z i := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => a, fun _ => by simpa using h, by simp⟩
  | succ n ih =>
    rw [abs_le, pow_succ] at h
    obtain ⟨z,b,e⟩ := ih (a := a / 2) (abs_le.mpr (by omega))
    refine ⟨Fin.cases (a % 2) z, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact abs_le.mpr (show -(1 : ℤ) ≤ a % 2 ∧ a % 2 ≤ 1 by omega)
      | succ i => exact b i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, one_mul, pow_succ', mul_assoc, ← Finset.mul_sum, ← e]
    omega

lemma split (k : ℕ) :
    ∃ z : ℚ → Index k → ℤ, ∀ x, Small k x →
      (∀ i, |z x i| ≤ 1) ∧ x = ∑ i, (2:ℚ)^((i.val:ℤ)-k) * z x i := by
  classical
  apply Classical.axiomOfChoice (r := fun x (z : Index k → ℤ) => Small k x →
    (∀ i, |z i| ≤ 1) ∧ x = ∑ i, (2:ℚ)^((i.val:ℤ)-k) * z i)
  intro x
  by_cases hx : Small k x
  · obtain ⟨b,a,e⟩ := hx
    have h : |(a : ℚ)| ≤ 2 ^ (2*k) := by
      rw [← e, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^k), two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right b (by positivity)
    obtain ⟨z,hz,ez⟩ := signed (a := a) (n := 2*k) (by exact_mod_cast h)
    refine ⟨z,fun _ => ⟨hz,?_⟩⟩
    simp only [zpow_sub₀ (NeZero.ne (2:ℚ)), zpow_natCast, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff (by positivity), e, ez]
    simp
  · exact ⟨0, fun h => (hx h).elim⟩

end Digits

variable [Fintype S]

def TritPure (L : Layout S X) (f : X → ℤ) : Prop :=
  ∃ g : S → X → ℤ, (∀ s, L.At s (g s)) ∧
    (∀ s x, |g s x| ≤ 1) ∧ ∀ x, f x = ∏ s, g s x

lemma TritPure.abs {f : X → ℤ} (h : TritPure L f) (x : X) : |f x| ≤ 1 := by
  obtain ⟨g,_,b,e⟩ := h
  rw [e, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun s _ => b s x)

lemma TritPure.pure {f : X → ℤ} (h : TritPure L f) : L.Pure f := by
  obtain ⟨g,loc,_,e⟩ := h
  rw [funext e]
  exact Layout.pure_prod fun s _ => (loc s).pure

namespace Digits

private lemma zprod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (2:ℚ)^f i = (2:ℚ)^(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by decide : (2:ℚ) ≠ 0)]

def exp {k : ℕ} (i : S → Index k) : ℤ :=
  ∑ s, (((i s).val:ℤ) - (k:ℤ))

lemma exp_abs {k : ℕ} (i : S → Index k) : |exp i| ≤ (k * Fintype.card S : ℕ) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Nat.cast_mul, mul_comm (k:ℤ), ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  have : (i s).val < 2*k+1 := (i s).isLt
  exact abs_le.mpr (by omega)

lemma split_pure [DecidableEq S] {k : ℕ} {f : X → ℚ} (h : Pure k L f) :
    ∃ z : (S → Index k) → X → ℤ, (∀ i, TritPure L (z i)) ∧
      ∀ x, f x = ∑ i, (2:ℚ)^(exp i) * z i x := by
  classical
  obtain ⟨g,loc,sm,e⟩ := Pure.iff.mp h
  obtain ⟨Z,hZ⟩ := split k
  have eq s x := hZ _ (sm s x)
  refine ⟨fun i x => ∏ s, Z (g s x) (i s), ?_, ?_⟩
  · exact fun i => ⟨_, fun s => (loc s).then_apply (fun a => Z a (i s)),
      fun s x => (eq s x).1 _, fun _ => rfl⟩
  · intro x
    rw [e, Finset.prod_congr rfl (fun s _ => (eq s x).2), Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, Int.cast_prod, zprod, exp]

end Digits

variable [Fintype Y]

def TritRes (M : Layout S Y) (u : Y → ℤ) (L : Layout S X) (t : X → ℤ) : Prop :=
  ∃ f : X × Y → ℤ, TritPure (L.prod M) f ∧ ∀ x, t x = ∑ y, f (x,y) * u y

variable {t : X → ℤ} {u : Y → ℤ}

lemma TritRes.res (h : TritRes M u L t) : M.Res u L t := by
  obtain ⟨f,p,e⟩ := h
  rw [funext (fun x => (e x).trans (Finset.sum_congr rfl (fun y _ => mul_comm ..)))]
  have sw : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact Layout.res_kernel u (p.pure.pull sw)

lemma TritRes.abs (h : TritRes M u L t) {c : ℤ} (hu : ∀ y, |u y| ≤ c) (x) :
    |t x| ≤ Fintype.card Y * c := by
  obtain ⟨f,p,e⟩ := h
  rw [e, ← nsmul_eq_mul, ← Finset.card_univ]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
  rw [abs_mul]
  exact (mul_le_mul (p.abs _) (hu _) (abs_nonneg _) zero_le_one).trans (one_mul _).le

lemma Mixture.split_res {k r : ℕ} {f : X × Y → ℚ}
    (h : Mixture k r (L.prod M) f) (u : Y → ℤ) :
    ∃ (I : Type) (_ : Fintype I) (z : I → X → ℤ) (e : I → ℤ),
      Fintype.card I ≤ 2^r * (2*k+1)^Fintype.card S ∧
      (∀ i, |e i| ≤ (k * Fintype.card S : ℕ)) ∧ (∀ i, TritRes M u L (z i)) ∧
      ∀ x, applyK f (fun y => u y) x = ∑ i, (2:ℚ)^e i * z i x := by
  classical
  obtain ⟨J,_,g,c,p,e⟩ := h
  choose Z q eq using fun j => Digits.split_pure (p j)
  refine ⟨J × (S → Digits.Index k), inferInstance,
    fun i x => ∑ y, Z i.1 i.2 (x,y) * u y, fun i => Digits.exp i.2,
    ?_, fun i => Digits.exp_abs _, fun i => ⟨_, q i.1 i.2, fun _ => rfl⟩, ?_⟩
  · simpa [Digits.Index] using Nat.mul_le_mul_right ((2*k+1)^Fintype.card S) c
  · intro x
    rw [applyK_eq]
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e, eq, Finset.sum_mul, mul_assoc, Fintype.sum_prod_type]



-- === RankCircuits/Modular/Expansion.lean ===





variable {k m : ℕ} {x y : ℚ}

lemma Small.sub (hx : Small k x) (hy : Small k y) : Small (k+1) (x-y) := by
  constructor
  · rw [pow_succ, mul_two]
    exact (abs_sub ..).trans (add_le_add hx.1 hy.1)
  · rw [sub_mul]
    exact (hx.whole.relax (by omega)).sub (hy.whole.relax (by omega))

lemma Small.intCast {a : ℤ} (h : |a| ≤ 2^k) : Small k (a:ℚ) :=
  Whole.small ⟨a,rfl⟩ (by exact_mod_cast h)

private lemma error_parts (hx : Small k x) {b : ℕ} (h : Error b x) (hp : k+1 ≤ m) :
    ∃ a c : ℤ, |a| ≤ 2^m ∧ |c| ≤ 2^m ∧ x = 2^b * a + c / (2:ℚ)^(b+m) := by
  obtain ⟨a,ha⟩ := h
  let y := x - 2^b * a
  have whole : Whole (y * 2^(b+m)) := by
    unfold y
    rw [sub_mul]
    exact (hx.whole.relax (by omega)).sub
      (((Whole.two_pow _).mul ⟨_,rfl⟩).mul (Whole.two_pow _))
  obtain ⟨c,hc⟩ := whole
  refine ⟨a,c,?_,?_,?_⟩
  · have hh : |(a:ℚ)| ≤ 2^m := calc
      _ ≤ 2^b * |(a:ℚ)| := le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two)
      _ = |x-y| := by
        rw [show x-y = 2^b * a by unfold y; ring, abs_mul,
          abs_of_pos (by positivity : (0:ℚ)<2^b)]
      _ ≤ 2^(k+1) := by
        rw [pow_succ, mul_two]
        apply (abs_sub ..).trans
        exact add_le_add hx.1
          (ha.trans ((inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans
            (one_le_pow₀ one_le_two)))
      _ ≤ _ := pow_le_pow_right₀ one_le_two hp
    exact_mod_cast hh
  · have hh : |(c:ℚ)| ≤ 2^m := by
      rw [← hc, abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^(b+m))]
      refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
      rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact_mod_cast hh
  · rw [← hc, mul_div_cancel_right₀ _ (by positivity)]
    unfold y
    rw [add_sub_cancel]

variable {S X Y : Type}

private lemma errors {b : ℕ} {f : X → ℚ} (hf : ∀ x, Small k (f x))
    (he : ∀ x, Error b (f x)) (hm : k+1 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (z : I → X → ℤ) (e : I → ℤ),
      Fintype.card I = 2*(m+1) ∧
      (∀ i, |e i| ≤ (b + m : ℕ)) ∧ (∀ i, (∀ x, |z i x| ≤ 1) ∧ (b:ℤ) ≤ |e i|) ∧
      ∀ x, f x = ∑ i, (2:ℚ)^e i * z i x := by
  choose a c ha hc eq using fun x => error_parts (hf x) (he x) hm
  choose A s Aeq using fun x => Digits.signed (ha x)
  choose C t Ceq using fun x => Digits.signed (hc x)
  refine ⟨Fin (m+1) ⊕ Fin (m+1), inferInstance,
    Sum.elim (fun i x => A x i) (fun i x => C x i),
    Sum.elim (fun i => b + (i.val:ℤ)) (fun i => (i.val:ℤ) - (b+m:ℕ)),
    by simp [two_mul], ?_, ?_, ?_⟩
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      exact abs_le.mpr (by omega)
  · rintro (i|i)
    · exact ⟨fun x => s x i, (le_abs_self _).trans' (by simp)⟩
    · exact ⟨fun x => t x i, (neg_le_abs _).trans' (by simp only [Sum.elim_inr]; omega)⟩
  · intro x
    rw [eq, Aeq, Ceq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_add₀ (NeZero.ne (2:ℚ)),
      zpow_sub₀ (NeZero.ne (2:ℚ)), zpow_natCast, mul_assoc, Int.cast_sum,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum, Finset.sum_div,
      div_mul_eq_mul_div]

variable [Fintype S] [Fintype Y]

structure Expansion (L : Layout S X) (t : X → ℤ) (M : Layout S Y) (u : Y → ℤ)
    (b : ℕ) where
  I : Type
  [fin : Fintype I]
  z : I → X → ℤ
  e : I → ℤ
  exact_eq (x : X) : (t x : ℚ) = ∑ i, (2:ℚ) ^ e i * z i x
  valid (i) : TritRes M u L (z i) ∨ ((∀ x, |z i x| ≤ 1) ∧ (b:ℤ) ≤ |e i|)

instance expansionFinInst {L : Layout S X} {t : X → ℤ} {M : Layout S Y} {u : Y → ℤ} {b : ℕ}
    (P : Expansion L t M u b) : Fintype P.I := P.fin


variable {L : Layout S X} {M : Layout S Y} {t : X → ℤ} {u : Y → ℤ} {b : ℕ}

lemma Approx.expansion {r c d : ℕ}
    (h : Approx b k r L (fun x => t x) M (fun y => u y))
    (ht : ∀ x, |t x| ≤ 2^c) (hu : ∀ y, |u y| ≤ 2^c)
    (hd : Fintype.card Y ≤ 2^d)
    (hm : k*Fintype.card S + r + c + d + 2 ≤ m) :
    ∃ P : Expansion L t M u b,
      Fintype.card P.I ≤ 2^r * (2*k+1)^Fintype.card S + 2*(m+1) ∧
      ∀ i, |P.e i| ≤ (b+m:ℕ) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨I,_,z,e,ci,be,v,eq⟩ := hf.split_res u
  have sm x : Small (k*Fintype.card S+r+c+d+1) (t x - applyK f (fun y => u y) x) := by
    rw [applyK_eq]
    exact ((Small.intCast (ht x)).mono (by omega)).sub
      (Small.sum (fun y _ => (hf.entry _).mul (Small.intCast (hu y))) (by simpa))
  obtain ⟨J,_,z',e',cj,be',v',eq'⟩ := errors sm he hm
  refine ⟨{ I := I ⊕ J, z := Sum.elim z z', e := Sum.elim e e'
            exact_eq := ?_, valid := ?_ }, ?_, ?_⟩
  · intro x
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← eq, ← eq', add_sub_cancel]
  · rintro (i|j)
    · exact .inl (v i)
    · exact .inr (v' j)
  · change Fintype.card (I ⊕ J) ≤ _
    rw [Fintype.card_sum, cj]
    exact Nat.add_le_add_right ci _
  · rintro (i|j)
    · exact (be i).trans (by omega)
    · exact be' j

lemma Expansion.abs {d : ℕ} (P : Expansion L t M u b)
    (hu : ∀ y, |u y| ≤ 1) (hd : Fintype.card Y ≤ 2^d)
    (i : P.I) (x : X) : |(P.z i x : ℚ)| ≤ 2^d := by
  have h : |P.z i x| ≤ 2^d := by
    rcases P.valid i with h | h
    · apply (h.abs hu x).trans
      rw [mul_one]
      exact_mod_cast hd
    · exact (h.1 x).trans (one_le_pow₀ one_le_two)
  exact_mod_cast h



-- === RankCircuits/Modular/Rates.lean ===





open Filter

private lemma slow0 (k s : ℕ) :
    ∀ᶠ n : ℕ in atTop, (k*n)^s ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt s one_lt_two).const_mul ((k:ℝ)^s)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n a
  change (k:ℝ)^s * ((n:ℝ)^s / 2^n) < 1 at a
  rw [← mul_div_assoc, ← mul_pow, div_lt_one (by positivity)] at a
  exact_mod_cast a.le

private lemma slow (k s : ℕ) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (2*(k*n+1))^s ≤ 2^(n/r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (slow0 (2*(k*r*2+1)) s)
  filter_upwards [eventually_ge_atTop ((N+1)*r)] with n hn
  have a : N+1 ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr hn
  have b : n ≤ r*(2*(n/r)) :=
    (Nat.lt_mul_div_succ n hr).le.trans (Nat.mul_le_mul_left _ (by omega))
  have c := Nat.mul_le_mul_left k b
  refine (Nat.pow_le_pow_left ?_ s).trans (hN (n/r) (by omega))
  rw [mul_assoc 2 (k*r*2+1), add_mul, mul_assoc (k*r), mul_assoc k]
  omega

private lemma count (k m s : ℕ) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      2^(n/(a*3)) * (2*(k*n)+1)^s + 2*(m*n+1) ≤ 2^(n/a) := by
  have h : 0 < a*3 := by omega
  filter_upwards [slow k s h, slow m 1 h, eventually_ge_atTop a] with n h₁ h₂ hn
  rw [pow_one] at h₂
  let r := n/(a*3)
  calc
    _ ≤ 2^(r+r) + 2^(r+r) := by
      apply Nat.add_le_add
      · rw [pow_add]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) s).trans h₁)
      · exact h₂.trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right ..))
    _ ≤ _ := by
      have hna : 1 ≤ n/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa)
      rw [← mul_two, ← pow_succ]
      apply pow_le_pow_right₀ one_le_two
      unfold r
      rw [← Nat.div_div_eq_div_mul]
      omega

lemma asymptotic_expansion (S : Type) [Fintype S] (k b c d : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ v : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ {X Y : Type} [Fintype Y] {L : Layout S X} {M : Layout S Y}
        {t : X → ℤ} {u : Y → ℤ},
        Approx (b*n) (k*n) (n/(a*3)) L (fun x => t x) M (fun y => u y) →
        (∀ x, |t x| ≤ 2^(c*n)) → (∀ y, |u y| ≤ 2^(c*n)) →
        Fintype.card Y ≤ 2^(d*n) →
        ∃ P : Expansion L t M u (b*n),
          Fintype.card P.I ≤ 2^(n/a) ∧ ∀ i, |P.e i| ≤ (v*n:ℕ) := by
  let m := k*Fintype.card S+c+d+3
  refine ⟨b+m, ?_⟩
  filter_upwards [count k m (Fintype.card S) ha, eventually_ge_atTop 1]
    with n hc hn X Y _ L M t u h ht hu hd
  obtain ⟨P,hc',he⟩ := h.expansion (m := m*n) ht hu hd (by
    unfold m
    rw [add_mul, add_mul, add_mul, mul_right_comm k _ n]
    have := Nat.div_le_self n (a*3)
    omega)
  exact ⟨P, hc'.trans hc, by rw [add_mul]; exact he⟩

variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
  {t : X → ℤ} {u : Y → ℤ}

lemma tpow_abs {c : ℤ} (ht : ∀ x, |t x| ≤ c)
    (n : ℕ) (x : Fin n → X) : |tpow t n x| ≤ c^n := by
  rw [tpow_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => ht (x i))).trans (by simp)

lemma cast_tpow (t : X → ℤ) (n : ℕ) :
    (fun x => ((tpow t n x : ℤ) : ℚ)) = tpow (fun x => (t x : ℚ)) n := by
  funext x
  simp only [tpow_apply, Int.cast_prod]

private lemma ibound [Finite X] (t : X → ℤ) : ∃ c : ℕ, ∀ x, |t x| ≤ 2^c := by
  obtain ⟨c,hc⟩ := bound_exists (fun x => (t x : ℚ))
  exact ⟨c, fun x => by exact_mod_cast hc x⟩

theorem Comparison.expansion [Fintype S] [Finite X] [Fintype Y]
    (h : Comparison L (fun x => t x) M (fun y => u y))
    (b : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ v : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ P : Expansion (L.pow n) (tpow t n) (M.pow n) (tpow u n) (b*n),
        Fintype.card P.I ≤ 2^(n/a) ∧ ∀ i, |P.e i| ≤ (v*n:ℕ) := by
  let := Fintype.ofFinite X
  obtain ⟨c,hc⟩ := ibound (Sum.elim t u)
  obtain ⟨k,hk⟩ := h.get b (show 0 < a*3 by omega)
  obtain ⟨v,hv⟩ := asymptotic_expansion S k b c (Fintype.card Y) ha
  refine ⟨v, ?_⟩
  filter_upwards [hv,hk] with n hv hk
  apply hv _ _ _ (card_words Y n)
  · rw [cast_tpow, cast_tpow]; exact hk
  · rw [pow_mul]; exact tpow_abs (fun x => hc (.inl x)) n
  · rw [pow_mul]; exact tpow_abs (fun y => hc (.inr y)) n



-- === RankCircuits/Fan/Trim.lean ===




namespace Expansion

variable {S X Y : Type} [Fintype S] [Finite X] [Fintype Y]
  {L : Layout S X} {M : Layout S Y} {t : X → ℤ} {u : Y → ℤ} {b d a y : ℕ}

private lemma trim (P : Expansion L t M u b)
    (hz : ∀ i x, |(P.z i x : ℚ)| ≤ 2^y)
    (hd : d ≤ b) (ha : a ≤ b) (i : P.I) :
    ∃ z A : X → ℤ, M.Res u L z ∧ ∀ x,
      |(2:ℚ)^((d:ℤ)+P.e i) * P.z i x - (z x + 2^(d+a) * A x)| ≤ 2^y := by
  have zero : M.Res u L (fun _ => 0) := by
    simpa using Layout.res_kernel u ((M.prod L).pure_const (0:ℤ))
  by_cases low : (d:ℤ)+P.e i ≤ 0
  · refine ⟨_, fun _ => 0, zero, fun x => ?_⟩
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, abs_mul,
      abs_of_pos (zpow_pos (by decide : (0:ℚ) < 2) ((d:ℤ)+P.e i))]
    have h : (2:ℚ)^((d:ℤ)+P.e i) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (one_le_two (α := ℚ)) low
    exact (mul_le_mul h (hz i x) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  by_cases high : (a:ℤ) ≤ P.e i
  · let n := (P.e i - a).toNat
    have h : (d:ℤ)+P.e i = ((d+a+n:ℕ):ℤ) := by unfold n; omega
    refine ⟨_, fun x => 2^n * P.z i x, zero, fun x => ?_⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_zero, Int.cast_ofNat, zero_add, h, zpow_natCast,
      pow_add _ _ n, mul_assoc, sub_self, abs_zero]
    positivity
  have r := (P.valid i).resolve_right (fun h => by have := le_abs.mp h.2; omega)
  let n := ((d:ℤ)+P.e i).toNat
  have h : (d:ℤ)+P.e i = n := by unfold n; omega
  refine ⟨_, fun _ => 0, r.res.trans (Layout.res_mul _ (L.pure_const (2^n))), fun x => ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero, h,
    zpow_natCast, mul_comm, sub_self, abs_zero]
  positivity

lemma clipped {m : ℕ} (P : Expansion L t M u b) (hc : Fintype.card P.I ≤ 2^m)
    (hz : ∀ i x, |(P.z i x : ℚ)| ≤ 2^y)
    (hd : d ≤ b) (ha : a ≤ b) :
    ∃ (z : P.I → X → ℤ) (A B : X → ℤ),
      (∀ i, M.Res u L (z i)) ∧
      (∀ x, 2^d * t x = (∑ i, z i x) + 2^(d+a) * A x + B x) ∧
      ∀ x, |B x| ≤ 2^(y+m) := by
  choose z A res h using P.trim hz hd ha
  refine ⟨z, fun x => ∑ i, A i x, fun x =>
    2^d*t x - ((∑ i, z i x) + 2^(d+a) * ∑ i, A i x), res,
    fun x => (add_sub_cancel ..).symm, fun x => ?_⟩
  apply (Int.cast_le (R := ℚ)).mp
  simp only [Int.cast_abs, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_sum, P.exact_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [pow_add _ y, mul_comm _ ((2:ℚ)^m)]
  refine abs_sum_bound ?_ (by positivity) (by simpa)
  intro i _
  simpa only [zpow_add₀ (NeZero.ne (2:ℚ)), zpow_natCast, mul_assoc] using h i x

omit [Finite X] in
lemma z_abs (P : Expansion L t M u b)
    (hu : ∀ j, |u j| ≤ 2^y) (hc : Fintype.card Y ≤ 2^y)
    (i) (x) : |(P.z i x : ℚ)| ≤ 2^(y+y) := by
  have : |P.z i x| ≤ 2^(y+y) := by
    rcases P.valid i with h|h
    · rw [pow_add]
      exact (h.abs hu x).trans (by gcongr; exact_mod_cast hc)
    · exact (h.1 x).trans (one_le_pow₀ one_le_two)
  exact_mod_cast this

end Expansion


end Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Mod