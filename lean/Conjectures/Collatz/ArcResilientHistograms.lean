import Mathlib

namespace ArcRes

open Finset
open scoped Classical

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def hOK (D h : ℕ) := D ≤ h ∧ h < 2*D ∧ 3 ≤ h ∧ h % 4 = 3
def C (h : ℕ) := (3*h+1)/2
noncomputable def X (k h t : ℕ) :=
  (Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
    T^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T^[i] x)

def D (s : ℕ) := 2^s
def B (s : ℕ) := 2^((s+3)/4)
def L (s : ℕ) := (Ioc (B s) ((s+1)^3*B s)).filter Nat.Prime
def P (s : ℕ) := (L s ×ˢ L s).filter (fun z => z.1 < z.2)
def U (s : ℕ) := range (2*D s)
def R (s : ℕ) := 2 * 2^(2*((s+3)/4))
def q (z : ℕ × ℕ) := z.1*z.2
def W (s : ℕ) (f : ℕ → ℚ) (z : ℕ × ℕ) (a : ℕ) :=
  ∑ i ∈ U s, if i % q z = a then f i else 0
noncomputable def Y (s h t i : ℕ) : ℚ := if h+i ∈ X s h t then 1 else 0
noncomputable def bad (s : ℕ) (f : ℕ → ℚ) (Z : ℕ × ℕ → ℕ → ℚ) :=
  (P s).filter (fun z => ∃ a : ℕ, a < q z ∧ Z z a ≠ W s f z a)
def close (s : ℕ) (f : ℕ → ℚ) (Z : ℕ × ℕ → ℕ → ℚ) :=
  2*(bad s f Z).card + R s < (P s).card

lemma r_eq (s : ℕ) : R s = 2 * B s ^ 2 := by
  rw [R, B, mul_comm 2 ((s+3)/4), pow_mul]

/-- A uniform elementary estimate on the interval endpoint suffices for Chebyshev. -/
lemma many (s : ℕ) (hs : 32 ≤ s) : 4 * ((s+1)*B s) ≤ (L s).card := by
  let n := (s+1)^3 * B s
  have bp : 0 < B s := by unfold B; positivity
  have n4 : 4 ≤ n := by
    have low : 4 ≤ (s+1)^3 := by
      exact le_trans (show 4 ≤ 2^3 by decide) (Nat.pow_le_pow_left (by omega) 3)
    exact low.trans (Nat.le_mul_of_pos_right _ bp)
  have upper : n ≤ 2^(4*(s+1)) := by
    unfold n B
    have p : s+1 ≤ 2^(s+1) := (Nat.lt_two_pow_self).le
    calc
      _ ≤ (2^(s+1))^3 * 2^(s+1) := Nat.mul_le_mul (Nat.pow_le_pow_left p 3)
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have lp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have lg : Real.log (n:ℝ) ≤ (4*((s:ℝ)+1))*Real.log 2 := by
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      (show (n:ℝ) ≤ 2^(4*(s+1)) by exact_mod_cast upper)
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have wide : 5*((s+1)*B s)*(4*(s+1)) ≤ n := by
    calc
      _ = 20*((s+1)^2*B s) := by ring
      _ ≤ (s+1)*((s+1)^2*B s) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold n; ring
  have cnt : 5*((s+1)*B s) ≤ Nat.primeCounting n := by
    suffices (↑(5*((s+1)*B s)) : ℝ) ≤ Nat.primeCounting n by exact_mod_cast this
    refine le_trans ?_ (Chebyshev.pi_ge_of_four_le n4)
    rw [le_div_iff₀ lp]
    refine (mul_le_mul_of_nonneg_left lg (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide)
      (Real.log_nonneg (by norm_num))
  have sub : Nat.primesLE n ⊆ L s ∪ range (B s + 1) := by
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    by_cases e : B s < p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨e,h1⟩,h2⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have cap := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, card_range] at cap
  have len := Nat.mul_le_mul_right (B s) (show 2 ≤ s+1 by omega)
  omega

lemma plenty : ∃ S : ℕ, ∀ s : ℕ, S ≤ s → (s+1)^2 * R s < (P s).card := by
  refine ⟨32,fun s hs => ?_⟩
  have sub : (L s).offDiag ⊆ P s ∪ (P s).image Prod.swap := by
    intro z hz
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp hz
    rcases ne.lt_or_gt with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,e⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z.swap,
        mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,e⟩,Prod.swap_swap _⟩)
  have cap := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_image_le (s := P s) (f := Prod.swap)) _)
  rw [offDiag_card] at cap
  have many' := many s hs
  have bp : 0 < B s := by unfold B; positivity
  have hp : 0 < (s+1)*B s := by positivity
  rw [r_eq]
  have upper : (L s).card * (L s).card ≤ (P s).card + (P s).card + (L s).card := by omega
  nlinarith only [upper, Nat.mul_self_le_mul_self many',
    Nat.mul_le_mul_left (L s).card (show 4 ≤ (L s).card by omega),
    show 0 < ((s+1)*B s)^2 by positivity]

variable {s : ℕ} {J : Finset (ℕ × ℕ)} {z w : ℕ × ℕ}

lemma primes (h : z ∈ P s) :
    z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ B s < z.1 := by
  obtain ⟨hz,lt⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  exact ⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2,lt,
    (mem_Ioc.mp (mem_filter.mp h1).1).1⟩

lemma bigger (h : z ∈ P s) (g : w ∈ P s) (e : q z = q w) : z.2 ≤ w.2 := by
  have dv : z.2 ∣ q w := e ▸ (show z.2 ∣ q z from dvd_mul_left _ _)
  unfold q at dv
  obtain ⟨p,r,l,_⟩ := primes g
  rcases (primes h).2.1.dvd_mul.mp dv with a|b
  · exact (Nat.le_of_dvd p.pos a).trans l.le
  · exact Nat.le_of_dvd r.pos b

lemma unique (h : z ∈ P s) (g : w ∈ P s) (e : q z = q w) : z = w := by
  have f := le_antisymm (bigger h g e) (bigger g h e.symm)
  unfold q at e
  rw [← f] at e
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (primes h).2.1.pos e) f

lemma capacity (h : z ∈ P s) : B s ^ 2 ≤ Nat.totient (q z) := by
  obtain ⟨p,r,l,b⟩ := primes h
  have co : Nat.Coprime z.1 z.2 := by
    apply p.coprime_iff_not_dvd.mpr
    exact fun hd => (Nat.dvd_prime r).mp hd |>.elim p.ne_one l.ne
  rw [q,Nat.totient_mul co,Nat.totient_prime p,Nat.totient_prime r,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

noncomputable def rootsFor (z : ℕ × ℕ) := primitiveRoots (q z) ℂ

lemma enough (sub : J ⊆ P s) (hj : R s < J.card) :
    2 * D s < (J.biUnion rootsFor).card := by
  have dis : (J : Set (ℕ × ℕ)).PairwiseDisjoint rootsFor := by
    intro u hu v hv ne
    refine Finset.disjoint_left.mpr (fun x hx hy => ne ?_)
    exact unique (sub hu) (sub hv) ((isPrimitiveRoot_of_mem_primitiveRoots hx).unique
      (isPrimitiveRoot_of_mem_primitiveRoots hy))
  have d : D s ≤ (B s ^ 2) * (B s ^ 2) := by
    rw [D,B,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [card_biUnion dis]
  calc
    _ ≤ 2 * ((B s ^ 2) * (B s ^ 2)) := Nat.mul_le_mul_left 2 d
    _ = R s * B s ^ 2 := by rw [r_eq,mul_assoc]
    _ < J.card * B s ^ 2 := Nat.mul_lt_mul_of_pos_right hj (by unfold B; positivity)
    _ = ∑ _ ∈ J, B s ^ 2 := by simp
    _ ≤ _ := sum_le_sum fun u hu => by
      rw [rootsFor,Complex.card_primitiveRoots]
      exact capacity (sub hu)

noncomputable def poly (s : ℕ) (f : ℕ → ℚ) : Polynomial ℂ :=
  ∑ i ∈ U s, Polynomial.monomial i (f i : ℂ)

/-- On roots of unity each full table evaluates the same polynomial. -/
lemma fold (f : ℕ → ℚ) (hz : z ∈ P s) {x : ℂ} (hx : x ∈ rootsFor z) :
    (poly s f).eval x = ∑ a ∈ range (q z), (W s f z a : ℂ) * x^a := by
  have px := isPrimitiveRoot_of_mem_primitiveRoots hx
  have pos : 0 < q z := Nat.mul_pos (primes hz).1.pos (primes hz).2.1.pos
  simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_monomial, W,
    Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := range (q z))]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt i pos))]
  rw [px.eq_orderOf, pow_mod_orderOf]

lemma kernel (sub : J ⊆ P s) (hj : R s < J.card) {f : ℕ → ℚ}
    (kill : ∀ z ∈ J, ∀ a < q z, W s f z a = 0) {b : ℕ} (hb : b ∈ U s) :
    f b = 0 := by
  have zero : poly s f = 0 := by
    by_contra ne
    have inc : J.biUnion rootsFor ⊆ (poly s f).roots.toFinset := by
      intro x hx
      obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hx
      rw [Multiset.mem_toFinset,Polynomial.mem_roots ne,Polynomial.IsRoot,fold f (sub hu) hr]
      exact sum_eq_zero fun a ha => by rw [kill u hu a (mem_range.mp ha)]; simp
    have cap := (card_le_card inc).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    apply (enough sub hj).not_ge (cap.trans ?_)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      fun _ hi => (Polynomial.natDegree_monomial_le _).trans (mem_range.mp hi).le
  have val := congrArg (fun p : Polynomial ℂ => p.coeff b) zero
  simp [poly, Polynomial.coeff_monomial, Finsupp.single_apply,hb] at val
  exact val

def cell (s : ℕ) (z : ℕ × ℕ) (a : ℕ) : (ℕ → ℚ) →ₗ[ℚ] ℚ where
  toFun f := W s f z a
  map_add' f g := by
    unfold W
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; split <;> simp
  map_smul' r f := by
    simp only [W, RingHom.id_apply, smul_eq_mul, Pi.smul_apply, mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp

/-- The coordinate functional lies in the span of the surviving cells, even
though the common source space contains all rational sequences. -/
lemma recovery (sub : J ⊆ P s) (hj : R s < J.card) (b : ℕ) (hb : b ∈ U s) :
    ∃ c : ℕ × ℕ → ℕ → ℚ, ∀ f : ℕ → ℚ,
      f b = ∑ z ∈ J, ∑ a ∈ range (q z), c z a * W s f z a := by
  let I : Finset (Σ _ : ℕ × ℕ, ℕ) := J.sigma (fun z => range (q z))
  let A (i : ↥I) := cell s i.1.1 i.1.2
  let K : (ℕ → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj b
  have k : ⨅ i, LinearMap.ker (A i) ≤ LinearMap.ker K := by
    intro f hf
    change f b = 0
    refine kernel sub hj (fun u hu a ha => ?_) hb
    let i : ↥I := ⟨⟨u,a⟩,mem_sigma.mpr ⟨hu,mem_range.mpr ha⟩⟩
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf i)
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (mem_span_of_iInf_ker_le_ker k)
  let c (z : ℕ × ℕ) (a : ℕ) := if h : (⟨z,a⟩ : Σ _ : ℕ × ℕ, ℕ) ∈ I then
    d ⟨⟨z,a⟩,h⟩ else 0
  refine ⟨c,fun f => ?_⟩
  let g (i : Σ _ : ℕ × ℕ, ℕ) := c i.1 i.2 * W s f i.1 i.2
  suffices f b = ∑ i ∈ I, g i by
    unfold I at this
    rw [sum_sigma] at this
    exact this
  rw [← sum_attach]
  change K f = _
  rw [← hd,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  change d i * W s f i.1.1 i.1.2 = _
  simp only [g,c, Sigma.eta, i.property, dite_true,Subtype.coe_eta]

lemma agree {f g : ℕ → ℚ} {Z : ℕ × ℕ → ℕ → ℚ} (hf : close s f Z) (hg : close s g Z)
    (b : ℕ) (hb : b ∈ U s) : f b = g b := by
  let J := P s \ (bad s f Z ∪ bad s g Z)
  have sub : J ⊆ P s := sdiff_subset
  have count : R s < J.card := by
    have cap : (P s).card ≤ J.card + (bad s f Z ∪ bad s g Z).card :=
      card_le_card_sdiff_add_card
    unfold close at hf hg
    have bd := card_union_le (bad s f Z) (bad s g Z)
    omega
  obtain ⟨c,eq⟩ := recovery sub count b hb
  rw [eq f,eq g]
  refine sum_congr rfl fun u hu => sum_congr rfl fun a ha => ?_
  have no := (mem_sdiff.mp hu).2
  have e : Z u a = W s f u a := by
    by_contra ne
    exact no (mem_union_left _ (mem_filter.mpr ⟨sub hu,a,mem_range.mp ha,ne⟩))
  have d : Z u a = W s g u a := by
    by_contra ne
    exact no (mem_union_right _ (mem_filter.mpr ⟨sub hu,a,mem_range.mp ha,ne⟩))
  rw [← e,← d]

noncomputable def readout (s : ℕ) (Z : ℕ × ℕ → ℕ → ℚ) : ℕ → ℚ :=
  if h : ∃ f, close s f Z then Classical.choose h else 0

lemma read (s : ℕ) (f : ℕ → ℚ) (Z : ℕ × ℕ → ℕ → ℚ) (h : close s f Z) :
    ∀ b ∈ U s, readout s Z b = f b := by
  have ex : ∃ g, close s g Z := ⟨f,h⟩
  rw [readout,dite_eq_left ex]
  exact agree (Classical.choose_spec ex) h

lemma honest (h : R s < (P s).card) (f : ℕ → ℚ) : close s f (W s f) := by
  simpa [close,bad] using h

lemma center {h : ℕ} (ok : hOK (D s) h) :
    C h - h ∈ U s ∧ h + (C h - h) = C h ∧ T h = C h := by
  unfold hOK at ok
  unfold U T C
  rw [mem_range]
  split <;> omega

lemma rises {h : ℕ} (hh : 3 ≤ h) (low : ∀ i : ℕ, h ≤ T^[i] h) : h % 4 = 3 := by
  have a : h ≤ T h := low 1
  have b : h ≤ T (T h) := low 2
  unfold T at a b
  split at a <;> split_ifs at b <;> omega

/-- A return from the first successor may be made arbitrarily long just by
going around the same cycle, with no injectivity requirement. -/
lemma long_return {h p : ℕ} (ok : hOK (D s) h) (hp : 0 < p)
    (per : Function.IsPeriodicPt T p h) (low : ∀ i : ℕ, h ≤ T^[i] h) :
    ∃ t, C h ∈ X s h t := by
  let m := p*(s+2)-1
  have len : s+2 ≤ p*(s+2) := Nat.le_mul_of_pos_left _ hp
  have step := (center ok).2.2
  have ret : T^[m] (C h) = h := by
    rw [← step,← Function.iterate_succ_apply,show m.succ = p*(s+2) by unfold m; omega]
    exact per.mul_const _
  refine ⟨m,mem_filter.mpr ⟨mem_Ioo.mpr ?_,?_,m,?_,?_,le_rfl,ret,?_⟩⟩
  · unfold hOK at ok
    unfold C
    omega
  · unfold hOK at ok
    rw [Nat.odd_iff]
    unfold C
    omega
  · unfold m
    omega
  · unfold m
    omega
  · intro i _
    rw [← step,← Function.iterate_succ_apply]
    exact low _

def bounded := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M

/-- The least point in each cycle determines the whole cycle. Finitely many
possible least points give a uniform bound even without a period estimate. -/
lemma bound_min (N : ℕ)
    (small : ∀ h p : ℕ, 0 < p → Function.IsPeriodicPt T p h →
      (∀ i : ℕ, h ≤ T^[i] h) → h < N) : bounded := by
  let top (h : ℕ) := (range (Function.minimalPeriod T h)).sup fun i => T^[i] h
  refine ⟨(range N).sup top, fun x p _ hp hx => ?_⟩
  have per : Function.IsPeriodicPt T p x := hx
  have ex : ∃ h, ∃ i : ℕ, T^[i] x = h := ⟨x,0,rfl⟩
  let h := Nat.find ex
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  change T^[i] x = h at hi
  have hper : Function.IsPeriodicPt T p h := hi ▸ per.apply_iterate i
  have low (j : ℕ) : h ≤ T^[j] h :=
    Nat.find_min' ex ⟨j+i,by rw [Function.iterate_add_apply,hi]⟩
  have cap := small h p hp hper low
  have back : T^[p-i % p] h = x := by
    rw [← hi,← per.iterate_mod_apply i,← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.mod_lt i hp).le]
    exact hx
  apply le_trans _ (le_sup (f := top) (mem_range.mpr cap))
  let k := Function.minimalPeriod T h
  have pk : 0 < k := hper.minimalPeriod_pos hp
  have hit : T^[(p-i % p) % k] h = x :=
    (Function.iterate_mod_minimalPeriod_eq).trans back
  rw [← hit]
  exact le_sup (f := fun j => T^[j] h) (mem_range.mpr (Nat.mod_lt _ pk))

theorem criterion :
    bounded ↔ (∃ S : ℕ, ∀ (s h t : ℕ) (Z : ℕ × ℕ → ℕ → ℚ),
      S ≤ s → hOK (D s) h → close s (Y s h t) Z → readout s Z (C h - h) < 1/2) := by
  constructor
  · rintro ⟨M,hm⟩
    refine ⟨M,fun s h t Z hs ok good => ?_⟩
    obtain ⟨idx,add,step⟩ := center ok
    have no : C h ∉ X s h t := by
      intro yes
      obtain ⟨_,_,m,_,_,_,ret,_⟩ := mem_filter.mp yes
      have cyc : T^[m.succ] h = h := by rw [Function.iterate_succ_apply,step,ret]
      have cap := hm h _ (by have := ok.2.2.1; omega) (Nat.succ_pos _) cyc
      exact (hs.trans_lt (Nat.lt_two_pow_self.trans_le ok.1)).not_ge cap
    rw [read _ _ _ good _ idx, Y, add, ite_eq_right no]
    norm_num
  rintro ⟨S,hS⟩
  obtain ⟨A,hA⟩ := plenty
  refine bound_min (2^(S+A+2)) ?_
  intro h p hp per low
  by_contra! big
  have high : 3 ≤ h := by
    exact le_trans (show 3 ≤ 2^2 by decide) ((Nat.pow_le_pow_right (by decide)
      (show 2 ≤ S+A+2 by omega)).trans big)
  let s := Nat.log 2 h
  have high' : S+A+2 ≤ s := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr big
  have ok : hOK (D s) h := by
    refine ⟨Nat.pow_log_le_self 2 (by omega), ?_, high, rises high low⟩
    rw [D,← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨t,mem⟩ := long_return ok hp per low
  have many' : R s < (P s).card :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) (hA s (by omega))
  have good := honest many' (Y s h t)
  have impossible := hS s h t _ (by omega) ok good
  obtain ⟨idx,add,_⟩ := center ok
  rw [read _ _ _ good _ idx, Y, add, ite_eq_left mem] at impossible
  norm_num at impossible

end ArcRes

theorem Conjectures.Collatz.ArcResilientHistograms : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let hOK : ℕ → ℕ → Prop := fun D h => D ≤ h ∧ h < 2 * D ∧ 3 ≤ h ∧ h % 4 = 3;
    let C : ℕ → ℕ := fun h => (3*h+1)/2;
    let X : ℕ → ℕ → ℕ → Finset ℕ := fun k h t =>
      (Finset.Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
        T^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T^[i] x);
    
    let D : ℕ → ℕ := fun s => 2^s;
    let L : ℕ → Finset ℕ := fun s => (Finset.Ioc (2^((s+3)/4)) ((s+1)^3*2^((s+3)/4))).filter Nat.Prime;
    let P : ℕ → Finset (ℕ × ℕ) := fun s => (L s ×ˢ L s).filter (fun z => z.1 < z.2);
    let U : ℕ → Finset ℕ := fun s => Finset.range (2 * D s);
    let R : ℕ → ℕ := fun s => 2 * 2^(2*((s+3)/4));
    let q : ℕ × ℕ → ℕ := fun z => z.1*z.2;
    let W : ℕ → (ℕ → ℚ) → ℕ × ℕ → ℕ → ℚ := fun s f z a =>
      ∑ i ∈ U s, if i % q z = a then f i else 0;
    let Y : ℕ → ℕ → ℕ → ℕ → ℚ := fun s h t i => if h+i ∈ X s h t then 1 else 0;
    let close : ℕ → (ℕ → ℚ) → (ℕ × ℕ → ℕ → ℚ) → Prop := fun s f Z =>
      2 * ((P s).filter (fun z => ∃ a : ℕ, a < q z ∧ Z z a ≠ W s f z a)).card + R s < (P s).card;
    (∃ S : ℕ, ∀ s : ℕ, S ≤ s → (s+1)^2 * R s < (P s).card) ∧
    (∀ (s : ℕ) (J : Finset (ℕ × ℕ)), J ⊆ P s → R s < J.card →
      ∀ b ∈ U s, ∃ c : ℕ × ℕ → ℕ → ℚ, ∀ f : ℕ → ℚ,
        f b = ∑ z ∈ J, ∑ a ∈ Finset.range (q z), c z a * W s f z a) ∧
    (∃ readout : ℕ → (ℕ × ℕ → ℕ → ℚ) → ℕ → ℚ,
      (∀ (s : ℕ) (f : ℕ → ℚ) (Z : ℕ × ℕ → ℕ → ℚ), close s f Z →
        ∀ b ∈ U s, readout s Z b = f b) ∧
      ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔ (∃ S : ℕ, ∀ (s h t : ℕ) (Z : ℕ × ℕ → ℕ → ℚ),
        S ≤ s → hOK (D s) h → close s (Y s h t) Z → readout s Z (C h - h) < 1/2))))) := by
  dsimp only
  exact ⟨ArcRes.plenty,fun _ _ sub hj => ArcRes.recovery sub hj,
    ArcRes.readout,ArcRes.read,ArcRes.criterion⟩
